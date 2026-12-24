import FCT.Red.R56
import FCT.Bulk.Crit
set_option maxRecDepth 100000
/-! Controls for the contraction side checks of configuration 280: run `lake env lean Tests/Contraction.lean`. -/
open FCT.Bulk FCT.Near FCT.Cfg
noncomputable abbrev cc := R280.C.cert
noncomputable abbrev LL := labels cc.al cc.be cc.rp cc.xs.length
noncomputable abbrev xx := cc.xs.map c280.eC
/-- no kept edge joins a country to itself -/
example : (List.range c280.m).all (fun y => (List.range cc.fd.length).all (fun a => !mcWP c280 cc.xs xx LL cc.fd [(a, a, y)])) = true := by decide +kernel
/-- every kept edge joins some two countries -/
example : (List.range c280.m).any (fun y => (List.range cc.fd.length).any (fun a => (List.range cc.fd.length).any (fun b => mcWP c280 cc.xs xx LL cc.fd [(a, b, y)]))) = true := by decide +kernel
example : mc9P c280 LL (cc.mu.drop 1) cc.fd = false := by decide +kernel
