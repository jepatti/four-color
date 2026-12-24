# References

Works cited on the site (docs/) and in this repository. Pages where each is used are listed after it.

## The proofs this work builds on

- K. Appel and W. Haken, Every planar map is four colorable. Part I: Discharging, *Illinois J. Math.* 21 (1977), 429–490. (The first proof of the theorem; RSST keep its approach of unavoidable sets and discharging with a smaller set and simpler rules.)  
  Used on: [History](docs/history.html)
- K. Appel, W. Haken and J. Koch, Every planar map is four colorable. Part II: Reducibility, *Illinois J. Math.* 21 (1977), 491–567.  
  Used on: [History](docs/history.html)
- N. Robertson, D. P. Sanders, P. Seymour and R. Thomas, The four-colour theorem, *J. Combin. Theory Ser. B* 70 (1997), 2–44.  
  Used on: [Reducibility](docs/reducibility.html), [Share rule](docs/share-rule.html), [Families](docs/families.html)
- N. Robertson, D. P. Sanders, P. Seymour and R. Thomas, Reducibility in the four-color theorem, arXiv:1401.6481 (2014), with the programs and data as ancillary files. <https://arxiv.org/abs/1401.6481>  
  Used on: [Reducibility](docs/reducibility.html)
- N. Robertson, D. P. Sanders, P. Seymour and R. Thomas, Discharging cartwheels, arXiv:1401.6485 (2014), with the programs and data as ancillary files. <https://arxiv.org/abs/1401.6485>  
  Used on: [Share rule](docs/share-rule.html)
- G. Gonthier, Formal proof — the four-color theorem, *Notices Amer. Math. Soc.* 55 (2008), 1382–1393. Coq (now Rocq) development with B. Werner: rocq-community/fourcolor. (Our statement of the theorem in the real plane transcribes its definitions.) <https://github.com/rocq-community/fourcolor>  
  Used on: [History](docs/history.html), [Lean](docs/lean.html)
- C. Emery, corun1024/4ct: a Lean 4 port of the Coq proof of the four color theorem, software repository, 2026 (snapshot used: commit 3db71e0). <https://github.com/corun1024/4ct>  
  Used on: [Lean](docs/lean.html)
- R. D. Barish, RBarish-UTokyo/FourColorTheorem-Lean4: a Lean 4 proof of the four color theorem, software repository, 2026 (commit 20fa345). (Another Lean proof of the theorem. An earlier version of our proofs was inspired by how it splits heavy checks; no code is taken from it.) <https://github.com/RBarish-UTokyo/FourColorTheorem-Lean4>  
  Used on: [Lean](docs/lean.html)
- H. Wang, Lean 4 Four Color Theorem Formalization: a Lean 4 proof along the lines of the 1997 paper, software repository, 2026. (Inspired how our proofs show that nearby countries are different when several edges are contracted; no code is taken from it.) <https://github.com/Harry-Tech-Guide/Lean-4-Four-Color-Theorem-Formalization>  
  Used on: [Lean](docs/lean.html)
- The mathlib Community, The Lean mathematical library, *Proc. CPP 2020*, 367–381.  
  Used on: [Lean](docs/lean.html)

## History of the problem

- A. Cayley, On the colouring of maps, *Proc. Roy. Geogr. Soc. (New Monthly Series)* 1 (1879), 259–261. (Records Guthrie's question, passed on by De Morgan in 1852.)  
  Used on: [History](docs/history.html)
- A. B. Kempe, On the geographical problem of the four colours, *Amer. J. Math.* 2 (1879), 193–200.  
  Used on: [History](docs/history.html), [Graph concepts](docs/background.html)
- P. G. Tait, Remarks on the previous communication [on Guthrie's note on the colouring of maps], *Proc. Roy. Soc. Edinburgh* 10 (1880), 729. <https://doi.org/10.1017/S0370164600044643>  
  Used on: [History](docs/history.html), [Graph concepts](docs/background.html)
- P. J. Heawood, Map colour theorem, *Quart. J. Pure Appl. Math.* 24 (1890), 332–338.  
  Used on: [History](docs/history.html), [Graph concepts](docs/background.html), [Lemmas](docs/lemmas.html)
- P. Wernicke, Über den kartographischen Vierfarbensatz, *Math. Ann.* 58 (1904), 413–426.  
  Used on: [History](docs/history.html), [Graph concepts](docs/background.html)
- G. D. Birkhoff, The reducibility of maps, *Amer. J. Math.* 35 (1913), 115–128.  
  Used on: [History](docs/history.html), [Graph concepts](docs/background.html), [How the proofs work](docs/method.html), [Lemmas](docs/lemmas.html), [Bernhart's wheels](docs/bernhart.html)
- H. Heesch, *Untersuchungen zum Vierfarbenproblem*, Bibliographisches Institut, Mannheim, 1969.  
  Used on: [History](docs/history.html), [Graph concepts](docs/background.html)
- H. Heesch, Chromatic reduction of the triangulations Tₑ, e = e₅ + e₇, *J. Combin. Theory Ser. B* 13 (1972), 46–55.  
  Used on: [Lemmas](docs/lemmas.html)

## Fans, belts and families

- P. Franklin, The four color problem, *Amer. J. Math.* 44 (1922), 225–236. (The even n−2 fan, and the n−3 fan at n = 6.)  
  Used on: [n−2 fan](docs/fan-n2.html), [n−3 fan](docs/fan-n3.html), [Families](docs/families.html), [Lemmas](docs/lemmas.html), [Bernhart's wheels](docs/bernhart.html)
- A. Errera, Une contribution au problème des quatre couleurs, *Bull. Soc. Math. France* 53 (1925), 42–55. <https://doi.org/10.24033/bsmf.1080>  
  Used on: [Graph concepts](docs/background.html), [Lemmas](docs/lemmas.html)
- C. E. Winn, On certain reductions in the four color problem, *J. Math. Phys.* 16 (1938), 159–171. (The n−3 fan at n = 7.)  
  Used on: [n−3 fan](docs/fan-n3.html), [Families](docs/families.html), [Lemmas](docs/lemmas.html), [Bernhart's wheels](docs/bernhart.html)
- C. E. Winn, A case of coloration in the four color problem, *Amer. J. Math.* 59 (1937), 515–528.  
  Used on: [Families](docs/families.html), [Lemmas](docs/lemmas.html)
- C. E. Winn, On the minimum number of polygons in an irreducible map, *Amer. J. Math.* 62 (1940), 406–416. (States the n−2 fan as known for every n > 7.)  
  Used on: [n−2 fan](docs/fan-n2.html), [Families](docs/families.html), [Home](docs/index.html)
- J. Mayer, Inégalités nouvelles dans le problème des quatre couleurs, *J. Combin. Theory Ser. B* 19 (1975), 119–149. (Section 3 lists the reductions known by 1975, with credits.)  
  Used on: [Families](docs/families.html), [Lemmas](docs/lemmas.html), [Bernhart's wheels](docs/bernhart.html)
- C. Chojnacki, A contribution to the four color problem, *Amer. J. Math.* 64 (1942), 36–54. (The n−3 fan for n = 7, independently of Winn, and n = 8, 9.)  
  Used on: [n−3 fan](docs/fan-n3.html), [Families](docs/families.html), [Bernhart's wheels](docs/bernhart.html)
- F. Bernhart, *Topics in graph theory related to the five color conjecture*, PhD thesis, Kansas State University, 1974, pp. 173–174. (Conjecture 7.8(a): wheels of 5s and 6s; Conjecture 7.8(b): the n−3 fan is reducible for every n.)  
  Used on: [n−3 fan](docs/fan-n3.html), [Families](docs/families.html), [Bernhart's wheels](docs/bernhart.html)
- W. Stromquist, *Some aspects of the four color problem*, PhD thesis, Harvard University, 1975. (2-extensions, 3-extensions, C*-irreducibility, the 5-legger and the triad.)  
  Used on: [Lemmas](docs/lemmas.html)
- F. Allaire and E. R. Swart, A systematic approach to the determination of reducible configurations in the four-color conjecture, *J. Combin. Theory Ser. B* 25 (1978), 339–362. (Lowering a degree keeps D-reducibility; Conjecture A.) <https://doi.org/10.1016/0095-8956(78)90010-2>  
  Used on: [Lemmas](docs/lemmas.html)
- F. Bernhart, On the characterization of reductions of small order, Research Report CORR 74-17, University of Waterloo, 1974. (Pentagon belts.)  
  Used on: [Home](docs/index.html)

## Other mathematics used

- C. Thomassen, Every planar graph is 5-choosable, *J. Combin. Theory Ser. B* 62 (1994), 180–181.  
  Used on: [Lemmas](docs/lemmas.html)
- G. D. Birkhoff and D. C. Lewis, Chromatic polynomials, *Trans. Amer. Math. Soc.* 60 (1946), 355–451. <https://www.ams.org/tran/1946-060-00/S0002-9947-1946-0018401-4/>  
  Used on: [Lemmas](docs/lemmas.html)
- W. T. Tutte, The matrix of chromatic joins, *J. Combin. Theory Ser. B* 57 (1993), 269–288. <https://doi.org/10.1006/jctb.1993.1021>  
  Used on: [Lemmas](docs/lemmas.html)
- S. Cautis and D. M. Jackson, The matrix of chromatic joins and the Temperley–Lieb algebra, *J. Combin. Theory Ser. B* 89 (2003), 109–155. <https://doi.org/10.1016/S0095-8956(03)00071-6>  
  Used on: [Lemmas](docs/lemmas.html)
- D. Marcotte, On the Birkhoff–Lewis equations, University of Waterloo. (The equations for rings of 4, 5 and 6.) <https://uwaterloo.ca/combinatorics-and-optimization/sites/default/files/uploads/documents/daniel-m.pdf>  
  Used on: [Lemmas](docs/lemmas.html)
- O. V. Borodin, Solution of problems of Kotzig and Grünbaum concerning the isolation of cycles in planar graphs, *Mat. Zametki* 46:5 (1989), 9–12; English translation *Math. Notes* 46 (1989), 835–837. (In a triangulation with minimum degree 5, some triangle has degree sum at most 17.)  
  Used on: [Lemmas](docs/lemmas.html)
- J. Tilley, Kempe-locking configurations, *Mathematics* 6 (2018), no. 12, 309. <https://doi.org/10.3390/math6120309>  
  Used on: [Lemmas](docs/lemmas.html)
- P. Hall, On representatives of subsets, *J. London Math. Soc.* 10 (1935), 26–30.  
  Used on: [Share rule](docs/share-rule.html)
- D. Brélaz, New methods to color the vertices of a graph, *Comm. ACM* 22 (1979), 251–256. (DSatur coloring.)  
  Used on: [Voronoi and dual](docs/voronoi.html)

## Data

- Natural Earth, admin-1 boundaries (public domain), via the chizu package on npm; simplified for the England map. <https://www.naturalearthdata.com/>  
  Used on: [History](docs/history.html)
