module

public import FCT.Cfg
public import FCT.RulesData
public meta import FCT.RulesData
meta import FCT.Cfg.Make

@[expose] public section

/-! 600 configurations: 581 of the 633 and 19 more, with the 32 rules of Robertson, Sanders, Seymour and Thomas. -/
namespace FCT.P600
pick_configs 652 without
  32 33 36 48 51 52 54 61 84 91 114 115 116 117 141 142 145 254 546 548 601 602 603 604 605 606 607 608 609 610 611 612
  613 614 615 616 617 618 619 620 621 622 623 624 625 626 627 628 629 630 631 632

abbrev rules : List FCT.Map.Rule := RulesData.all
end FCT.P600
