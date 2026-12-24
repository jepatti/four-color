module

public import Search.Plan

public section

/-!
# The search, with steps of bounded size

`bigPlan` is `Search.plan` with the classes in steps of at most `stepSize`, because the time of a step grows faster than its number of classes.
-/

namespace Search

def stepSize : Nat := 100

/-- the steps for the needed classes, each with its split and the classes it lands in: classes of one level and one split go together, at most
`stepSize` of them -/
def cutJoints (xs : Array (Key × Nat × Array Key)) : Array Joint := Id.run do
  let mut lv : Std.HashMap Key Nat := {}
  for (k, _, ls) in xs.reverse do lv := lv.insert k (ls.foldl (fun m q => max m (lv.getD q 0 + 1)) 0)
  let xs := (xs.map fun (k, sp, ls) => (lv.getD k 0, sp, kname k, k, ls)).qsort fun a b =>
    a.1 < b.1 || (a.1 == b.1 && (a.2.1 < b.2.1 || (a.2.1 == b.2.1 && a.2.2.1 < b.2.2.1)))
  let mut groups : Array (Nat × Nat × Array (Key × Array Key)) := #[]
  for (l, sp, _, x) in xs do
    match groups.back? with
    | some (l', sp', ks) => if l' == l && sp' == sp then groups := groups.pop.push (l, sp, ks.push x) else groups := groups.push (l, sp, #[x])
    | none => groups := groups.push (l, sp, #[x])
  let mut out := #[]
  for (l, sp, ks) in groups do
    let n := (ks.size + stepSize - 1) / stepSize
    for i in [0:n] do
      let part := ks.extract (i * ks.size / n) ((i + 1) * ks.size / n)
      let lands := part.foldl (fun (s : Std.HashSet Key) x => x.2.foldl (·.insert ·) s) {}
      out := out.push ⟨⟨"", part.map (·.1), l, sp, 1⟩, if lands.isEmpty then #[] else #[⟨"", lands.toArray.qsort fun a b => kname a < kname b, 0, 0, 1⟩]⟩
  return out

/-- a small part of `xs` that is enough, looked for among the first few first -/
def few {α} (ok : Array α → Bool) (xs : Array α) : Option (Array α) := Id.run do
  if ok #[] then return some #[]
  let mut n := 32
  repeat
    let ys := xs.extract 0 n
    if ok ys then return some (shrink ok ys)
    if n ≥ xs.size then break
    n := 4 * n
  return none

/-- **The search from the goals down.** The hint is taken at its word: a class of rank `r` may land in every class of lower rank. From these
only the ones that the step needs are kept, those that are needed anyway first, and they are looked at next, the lowest ranks first. A class
that does not win even then gets a higher rank, and the steps that relied on its rank are done again. A class is settled when all classes below it
have their steps; settled classes may be used whatever their rank, and come first. When a class fails again and again, the classes that it could
land in are tested one by one, and those that win with settled classes are settled too. So few classes are looked at that are not needed in the
end.
The result lists every class with its split and its landing classes, a class before those it lands in. -/
def searchDown (F : Form) (TL : Nat) (G : TN) (goals : Array Key) (rank : Key → Nat) (log : String → IO Unit) (NW : Nat := workers) :
    IO (Array (Key × Nat × Array Key)) := do
  let mut rk : Std.HashMap Key Nat := {}
  let mut base : Std.HashMap Nat TN := {}
  let mut sol : Std.HashMap Key (Nat × Array Key) := {}
  let mut old : Std.HashMap Key (Array Key) := {}   -- what a step that is done again relied on
  let mut settled : Std.HashSet Key := {}
  let mut order : Array Key := #[]                  -- the settled classes, each after those it lands in
  let mut pos : Std.HashMap Key Nat := {}           -- their places
  let mut fails : Std.HashMap Key Nat := {}
  let mut plain : Std.HashMap Key Bool := {}        -- the classes tested for a win without landings
  let mut hard : Std.HashSet Key := {}              -- the classes that failed often
  for k in goals do rk := rk.insert k (max 1 (rank k))
  for rnd in [0:100000] do
    -- what is needed now
    let mut need : Std.HashSet Key := goals.foldl (·.insert ·) {}
    let mut todo := goals
    let mut open_ : Array Key := #[]
    repeat
      if todo.isEmpty then break
      let mut nx := #[]
      for k in todo do match sol[k]? with
        | some (_, ls) => for q in ls do if !need.contains q then need := need.insert q; nx := nx.push q
        | none => open_ := open_.push k
      todo := nx
    let rk0 := rk
    if open_.isEmpty then
      let nd := need; let sol0 := sol
      let out := order.reverse.filter (nd.contains ·)
      for k in out do for q in (sol0.getD k (0, #[])).2 do
        if pos.getD q order.size ≥ pos.getD k 0 then throw (IO.userError s!"the class {kname k} lands in {kname q}, which comes later")
      log s!"{out.size} classes, {rnd} rounds, {sol.size} classes solved"
      return out.map fun k => (k, sol0.getD k (0, #[]))
    let part := ((open_.map fun k => (rk0.getD k 0, kname k, k)).qsort fun a b => a.1 < b.1 || (a.1 == b.1 && a.2.1 < b.2.1)).extract 0 16
    let top := (part[0]!.1, part.back!.1)
    let part := part.map (·.2.2)
    let t0 ← IO.monoMsNow
    let ps := (part.foldl (fun (a : Std.HashSet Nat) k => [0, 1, 2].foldl (fun a sp => a.insert (pattern F.h k sp)) a) {}).toArray
    let bs := base
    for (p, b) in ← parMap NW (ps.filter (!bs.contains ·)) fun p => (p, patPart F TL G p) do base := base.insert p b
    let bs0 := base; let nd := need; let old0 := old; let ps0 := pos; let n0 := order.size; let so0 := sol; let hd0 := hard
    let cs ← parMap NW part fun k => [0, 1, 2].map fun sp => cands F.h k sp
    -- first with the settled classes alone
    let quick ← parMap NW (part.zip cs) fun (k, cs) => Id.run do
      for (sp, cs) in [0, 1, 2].zip cs do
        let W := srcP F k sp
        let b0 := bs0.getD (pattern F.h k sp) default
        if winP W b0 then return some (sp, #[])
        let ok := fun xs => winP W (tgtP F b0 xs)
        let me := ps0.getD k n0
        let any := me < n0 || hd0.contains k
        let cs := cs.filter fun q => ps0.getD q.1 n0 < me && (any || so0.contains q.1)
        let (old, new) := cs.partition fun q => nd.contains q.1
        let some new := few (fun b => ok (b ++ old)) new | continue
        let old := shrink (fun a => ok (new ++ a)) old
        return some (sp, (new ++ old).foldl (fun a (x, _) => if a.contains x then a else a.push x) #[])
      return none
    for (k, s) in part.zip quick do if let some s := s then sol := sol.insert k s
    let tq ← IO.monoMsNow
    let rest := (part.zip (cs.zip quick)).filterMap fun (k, c, s) => if s.isSome then none else some (k, c)
    let part := rest.map (·.1); let cs := rest.map (·.2)
    -- for the others the ranks of the classes they can land in; whether a class really has the lowest rank is seen at once
    let mut ask : Std.HashSet Key := {}
    for l in cs do for c in l do for (q, _) in c do if !rk0.contains q then ask := ask.insert q
    let us ← parMap NW ask.toArray fun q => (q, max 1 (rank q))
    let ones := us.filterMap fun (q, u) => if u == 1 then some q else none
    let ps := (ones.foldl (fun (a : Std.HashSet Nat) k => [0, 1, 2].foldl (fun a sp => a.insert (pattern F.h k sp)) a) {}).toArray
    let bs := base
    for (p, b) in ← parMap NW (ps.filter (!bs.contains ·)) fun p => (p, patPart F TL G p) do base := base.insert p b
    let bs := base
    let us := us.filter (·.2 != 1) ++ (← parMap NW ones fun q =>
      (q, if [0, 1, 2].any fun s => winP (srcP F q s) (bs.getD (pattern F.h q s) default) then 1 else 2))
    for (q, u) in us do
      rk := rk.insert q u
      if !plain.contains q then plain := plain.insert q (u == 1)
    let t1 ← IO.monoMsNow
    let rk0 := rk; let st := settled
    let res ← parMap NW (part.zip cs) fun (k, cs) => Id.run do
      let r := rk0.getD k 0
      let before := old0.getD k #[]
      let mut best : Option (Nat × Array Key × Nat) := none
      for (sp, cs) in [0, 1, 2].zip cs do
        let W := srcP F k sp
        let b0 := bs.getD (pattern F.h k sp) default
        if winP W b0 then return some (sp, #[])
        let ok := fun xs => winP W (tgtP F b0 xs)
        let cs := cs.filter fun q => st.contains q.1 || rk0.getD q.1 0 < r
        let (old, new) := cs.partition fun q => nd.contains q.1 || before.contains q.1
        if !ok cs then continue
        let new := if ok old then #[] else shrink (fun b => ok (b ++ old)) new
        let (a, b) := old.partition fun q => !st.contains q.1
        let a := if ok (new ++ b) then #[] else shrink (fun a => ok (new ++ b ++ a)) a
        let old := a ++ shrink (fun b => ok (new ++ a ++ b)) b
        let ls := (new ++ old).foldl (fun a (x, _) => if a.contains x then a else a.push x) #[]
        let n := (ls.filter (!nd.contains ·)).size
        if n == 0 then return some (sp, ls)
        if best.all (n < ·.2.2) then best := some (sp, ls, n)
      return best.map fun (sp, ls, _) => (sp, ls)
    let mut bad := 0
    for (k, s) in part.zip res do
      if settled.contains k then throw (IO.userError s!"the class {kname k} is settled, but does not win")
      match s with
      | some s => sol := sol.insert k s
      | none =>
        let r := rk0.getD k 0 + 1
        if r > 60 then throw (IO.userError s!"the class {kname k} does not win")
        bad := bad + 1
        fails := fails.insert k (fails.getD k 0 + 1)
        rk := rk.insert k r
        let rk1 := rk
        for (k', _, ls) in sol.toArray do
          if rk1.getD k' 0 ≤ r && ls.contains k && !settled.contains k' then
            sol := sol.erase k'; old := old.insert k' ls; fails := fails.insert k' (fails.getD k' 0 + 1)
    repeat
      let st := settled
      let more := sol.toArray.filterMap fun (k, _, ls) => if !st.contains k && ls.all (st.contains ·) then some k else none
      if more.isEmpty then break
      for k in more.qsort fun a b => kname a < kname b do settled := settled.insert k; pos := pos.insert k order.size; order := order.push k
    -- the stubborn classes
    let fl := fails; let so := sol
    let hot := part.filter fun k => fl.getD k 0 ≥ 4 && !so.contains k
    if !hot.isEmpty then
      let t2 ← IO.monoMsNow
      let had := settled.size
      for (q, w) in plain.toArray do
        if w && !settled.contains q then
          settled := settled.insert q; pos := pos.insert q order.size; order := order.push q; sol := sol.erase q
      let rk0 := rk; let st := settled
      let near ← parMap NW hot fun k => (([0, 1, 2].toArray.flatMap fun sp => cands F.h k sp).map (·.1)).filter fun q => !st.contains q && rk0.getD q 0 ≤ rk0.getD k 0
      let us := (near.flatMap id).foldl (·.insert ·) ({} : Std.HashSet Key) |>.toArray.qsort fun a b => kname a < kname b
      let cs ← parMap NW us fun k => [0, 1, 2].map fun sp => cands F.h k sp
      let mut below : Std.HashSet Key := {}
      for l in cs do for c in l do for (q, _) in c do if !plain.contains q then below := below.insert q
      let far := below.toArray.qsort fun a b => kname a < kname b
      let ps := ((us ++ far).foldl (fun (a : Std.HashSet Nat) k => [0, 1, 2].foldl (fun a sp => a.insert (pattern F.h k sp)) a) {}).toArray
      let bs := base
      for (p, b) in ← parMap NW (ps.filter (!bs.contains ·)) fun p => (p, patPart F TL G p) do base := base.insert p b
      let bs := base
      let wins ← parMap NW far fun q => [0, 1, 2].any fun s => winP (srcP F q s) (bs.getD (pattern F.h q s) default)
      for (q, w) in far.zip wins do
        plain := plain.insert q w
        if w && !settled.contains q then
          settled := settled.insert q; pos := pos.insert q order.size; order := order.push q; sol := sol.erase q
      let mut left := us.zip cs
      repeat
        let st := settled
        let wins ← parMap NW left fun (k, cs) => ([0, 1, 2].zip cs).any fun (sp, cs) =>
          winP (srcP F k sp) (tgtP F (bs.getD (pattern F.h k sp) default) (cs.filter fun q => st.contains q.1))
        if !wins.any id then break
        for ((k, _), w) in left.zip wins do
          if w && !settled.contains k then
            settled := settled.insert k; pos := pos.insert k order.size; order := order.push k; sol := sol.erase k
        left := (left.zip wins).filterMap fun (x, w) => if w then none else some x
      log s!"  {hot.size} stubborn classes, {us.size} near them, {far.size} below these, {settled.size - had} settled, {left.size} left, {(← IO.monoMsNow) - t2} ms"
      for k in hot do fails := fails.insert k 0; hard := hard.insert k
    log s!"round {rnd}: settled {settled.size}, needed {need.size}, open {open_.size}, ranks {top}, tried {part.size}, failed {bad}, {us.size} new ranks {tq - t0} + {t1 - tq} ms, {(← IO.monoMsNow) - t1} ms"
  throw (IO.userError "too many rounds")

/-- `Search.plan` with these steps -/
def bigPlan (F : Frame) (size : Nat) (log : String → IO Unit) : IO Plan := do
  let A := F.ext
  let G := forget A
  let all := F.goals
  let ins ← parMap workers all (inside F.form G)
  let goals := (all.zip ins).filterMap fun (k, b) => if b then none else some k
  log s!"{all.size} classes of ring words, {goals.size} not among the words that extend"
  let R := (List.range (size + 1)).foldl (fun a k => if k ≥ F.l + 4 && (k - F.l - 4) % 2 == F.s % 2 then k else a) 0
  let H ← hintAt F G R
  let lost := goals.filter fun k => H.cls F.hd k == 255
  if !lost.isEmpty then throw (IO.userError s!"{lost.size} classes of words never win: the contraction is not enough")
  let mut W := cutJoints (← searchDown F.form F.TL (traceNfa G).tn goals (H.cls F.hd) log)
  let mut K := kbuild (cls F.form) (W.map (·.w))
  repeat
    let used := (K.lab.filterMap fun l => if l ≥ 0 then some l.toNat else none).foldl (·.insert ·) ({} : Std.HashSet Nat)
    if used.size == W.size then break
    let W0 := W
    W := (Array.range W.size).filterMap fun i => if used.contains i then some W0[i]! else none
    K := kbuild (cls F.form) (W.map (·.w))
  return ⟨F, G, A.names, F.words, W, K⟩

end Search
