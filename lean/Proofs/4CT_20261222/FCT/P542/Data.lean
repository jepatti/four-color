module

public import FCT.Cfg
public import FCT.RulesData
public import FCT.P542.Lines
public meta import FCT.RulesData
public meta import FCT.P542.Lines
public meta import FCT.ShareLines
meta import FCT.Cfg.Make

@[expose] public section

/-! 542 configurations: 523 of the 633 and 19 more, with the 32 rules of Robertson, Sanders, Seymour and Thomas and the lines of a share rule. -/
namespace FCT.P542
pick_configs 652 without
  19 32 33 36 48 51 52 54 56 61 84 87 91 101 114 115 116 117 122 123 141 142 145 154 155 156 162 170 172 191 196 198
  199 200 201 209 221 236 246 250 254 255 259 260 268 277 279 280 286 295 296 297 300 326 329 345 351 361 375 394 410
  414 425 454 456 469 473 481 483 485 497 498 499 513 515 520 546 548 601 602 603 604 605 606 607 608 609 610 611 612
  613 614 615 616 617 618 619 620 621 622 623 624 625 626 627 628 629 630 631 632

/-- the share rule, line by line -/
def share : List FCT.Map.Rule := lines7.map (shareRule 7) ++ lines8.map (shareRule 8)

abbrev rules : List FCT.Map.Rule := RulesData.all ++ share
end FCT.P542
