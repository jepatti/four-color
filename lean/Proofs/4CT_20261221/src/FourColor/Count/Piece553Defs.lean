import FourColor.Count.PieceW553
import FourColor.Count.Piece553B
import FourColor.Count.Chunk

namespace FourColor
namespace Count
namespace Piece553

-- The weight trie, built from the packed weights at elaboration time.
gen_wtree wtreeP := WTree.ofData 11 (unpackW 22 wbits wcount wpacked)

noncomputable def wtP : List Color → ℤ := wtreeP.get

-- The traces the bulk certificate leaves open, as a literal (any tree is sound; coverage is checked).
gen_ctree ktP := planesTree bm (Bulk.knownMask bm bR)

-- The contract tree of the piece, as a literal.
gen_ctree cctP := (contractCtree cfP).getD .empty

def gblk0 : List Chromogram := ((allPrefs 6).drop 0).take 24
def gblk1 : List Chromogram := ((allPrefs 6).drop 24).take 25
def gblk2 : List Chromogram := ((allPrefs 6).drop 49).take 23
def gblk3 : List Chromogram := ((allPrefs 6).drop 72).take 13
def gblk4 : List Chromogram := ((allPrefs 6).drop 85).take 12
def gblk5 : List Chromogram := ((allPrefs 6).drop 97).take 19
def gblk6 : List Chromogram := ((allPrefs 6).drop 116).take 20
def gblk7 : List Chromogram := ((allPrefs 6).drop 136).take 12
def gblk8 : List Chromogram := ((allPrefs 6).drop 148).take 48
def gblk9 : List Chromogram := ((allPrefs 6).drop 196).take 12
def gblk10 : List Chromogram := ((allPrefs 6).drop 208).take 32
def gblk11 : List Chromogram := ((allPrefs 6).drop 240).take 28
def gblk12 : List Chromogram := ((allPrefs 6).drop 268).take 12
def gblk13 : List Chromogram := ((allPrefs 6).drop 280).take 12
def gblk14 : List Chromogram := ((allPrefs 6).drop 292).take 29
def gblk15 : List Chromogram := ((allPrefs 6).drop 321).take 11
def gblk16 : List Chromogram := ((allPrefs 6).drop 332).take 9
def gblk17 : List Chromogram := ((allPrefs 6).drop 341).take 15
def gblk18 : List Chromogram := ((allPrefs 6).drop 356).take 29
def gblk19 : List Chromogram := ((allPrefs 6).drop 385).take 15
def gblk20 : List Chromogram := ((allPrefs 6).drop 400).take 48
def gblk21 : List Chromogram := ((allPrefs 6).drop 448).take 12
def gblk22 : List Chromogram := ((allPrefs 6).drop 460).take 36
def gblk23 : List Chromogram := ((allPrefs 6).drop 496).take 24
def gblk24 : List Chromogram := ((allPrefs 6).drop 520).take 12
def gblk25 : List Chromogram := ((allPrefs 6).drop 532).take 13
def gblk26 : List Chromogram := ((allPrefs 6).drop 545).take 31
def gblk27 : List Chromogram := ((allPrefs 6).drop 576).take 12
def gblk28 : List Chromogram := ((allPrefs 6).drop 588).take 36
def gblk29 : List Chromogram := ((allPrefs 6).drop 624).take 80
def gblk30 : List Chromogram := ((allPrefs 6).drop 704).take 65
def gblk31 : List Chromogram := ((allPrefs 6).drop 769).take 11
def gblk32 : List Chromogram := ((allPrefs 6).drop 780).take 9
def gblk33 : List Chromogram := ((allPrefs 6).drop 789).take 15
def gblk34 : List Chromogram := ((allPrefs 6).drop 804).take 29
def gblk35 : List Chromogram := ((allPrefs 6).drop 833).take 15
def gblk36 : List Chromogram := ((allPrefs 6).drop 848).take 48
def gblk37 : List Chromogram := ((allPrefs 6).drop 896).take 65
def gblk38 : List Chromogram := ((allPrefs 6).drop 961).take 71
def gblk39 : List Chromogram := ((allPrefs 6).drop 1032).take 13
def gblk40 : List Chromogram := ((allPrefs 6).drop 1045).take 12
def gblk41 : List Chromogram := ((allPrefs 6).drop 1057).take 19
def gblk42 : List Chromogram := ((allPrefs 6).drop 1076).take 20
def gblk43 : List Chromogram := ((allPrefs 6).drop 1096).take 12
def gblk44 : List Chromogram := ((allPrefs 6).drop 1108).take 13
def gblk45 : List Chromogram := ((allPrefs 6).drop 1121).take 31
def gblk46 : List Chromogram := ((allPrefs 6).drop 1152).take 12
def gblk47 : List Chromogram := ((allPrefs 6).drop 1164).take 36
def gblk48 : List Chromogram := ((allPrefs 6).drop 1200).take 24
def gblk49 : List Chromogram := ((allPrefs 6).drop 1224).take 24
def gblk50 : List Chromogram := ((allPrefs 6).drop 1248).take 37
def gblk51 : List Chromogram := ((allPrefs 6).drop 1285).take 12
def gblk52 : List Chromogram := ((allPrefs 6).drop 1297).take 15
def gblk53 : List Chromogram := ((allPrefs 6).drop 1312).take 20
def gblk54 : List Chromogram := ((allPrefs 6).drop 1332).take 20
def gblk55 : List Chromogram := ((allPrefs 6).drop 1352).take 16
def gblk56 : List Chromogram := ((allPrefs 6).drop 1368).take 40
def gblk57 : List Chromogram := ((allPrefs 6).drop 1408).take 17
def gblk58 : List Chromogram := ((allPrefs 6).drop 1425).take 55
def gblk59 : List Chromogram := ((allPrefs 6).drop 1480).take 57
def gblk60 : List Chromogram := ((allPrefs 6).drop 1537).take 15
def gblk61 : List Chromogram := ((allPrefs 6).drop 1552).take 17
def gblk62 : List Chromogram := ((allPrefs 6).drop 1569).take 35
def gblk63 : List Chromogram := ((allPrefs 6).drop 1604).take 60
def gblk64 : List Chromogram := ((allPrefs 6).drop 1664).take 128
def gblk65 : List Chromogram := ((allPrefs 6).drop 1792).take 12
def gblk66 : List Chromogram := ((allPrefs 6).drop 1804).take 20
def gblk67 : List Chromogram := ((allPrefs 6).drop 1824).take 33
def gblk68 : List Chromogram := ((allPrefs 6).drop 1857).take 31
def gblk69 : List Chromogram := ((allPrefs 6).drop 1888).take 160
def gblk70 : List Chromogram := ((allPrefs 6).drop 2048).take 12
def gblk71 : List Chromogram := ((allPrefs 6).drop 2060).take 9
def gblk72 : List Chromogram := ((allPrefs 6).drop 2069).take 15
def gblk73 : List Chromogram := ((allPrefs 6).drop 2084).take 29
def gblk74 : List Chromogram := ((allPrefs 6).drop 2113).take 15
def gblk75 : List Chromogram := ((allPrefs 6).drop 2128).take 17
def gblk76 : List Chromogram := ((allPrefs 6).drop 2145).take 35
def gblk77 : List Chromogram := ((allPrefs 6).drop 2180).take 60
def gblk78 : List Chromogram := ((allPrefs 6).drop 2240).take 17
def gblk79 : List Chromogram := ((allPrefs 6).drop 2257).take 52
def gblk80 : List Chromogram := ((allPrefs 6).drop 2309).take 15
def gblk81 : List Chromogram := ((allPrefs 6).drop 2324).take 29
def gblk82 : List Chromogram := ((allPrefs 6).drop 2353).take 31
def gblk83 : List Chromogram := ((allPrefs 6).drop 2384).take 112
def gblk84 : List Chromogram := ((allPrefs 6).drop 2496).take 69
def gblk85 : List Chromogram := ((allPrefs 6).drop 2565).take 63
def gblk86 : List Chromogram := ((allPrefs 6).drop 2628).take 196
def gblk87 : List Chromogram := ((allPrefs 6).drop 2824).take 72
def gblk88 : List Chromogram := ((allPrefs 6).drop 2896).take 184
def gblk89 : List Chromogram := ((allPrefs 6).drop 3080).take 12
def gblk90 : List Chromogram := ((allPrefs 6).drop 3092).take 13
def gblk91 : List Chromogram := ((allPrefs 6).drop 3105).take 31
def gblk92 : List Chromogram := ((allPrefs 6).drop 3136).take 12
def gblk93 : List Chromogram := ((allPrefs 6).drop 3148).take 20
def gblk94 : List Chromogram := ((allPrefs 6).drop 3168).take 33
def gblk95 : List Chromogram := ((allPrefs 6).drop 3201).take 31
def gblk96 : List Chromogram := ((allPrefs 6).drop 3232).take 48
def gblk97 : List Chromogram := ((allPrefs 6).drop 3280).take 52
def gblk98 : List Chromogram := ((allPrefs 6).drop 3332).take 13
def gblk99 : List Chromogram := ((allPrefs 6).drop 3345).take 31
def gblk100 : List Chromogram := ((allPrefs 6).drop 3376).take 24
def gblk101 : List Chromogram := ((allPrefs 6).drop 3400).take 72
def gblk102 : List Chromogram := ((allPrefs 6).drop 3472).take 116
def gblk103 : List Chromogram := ((allPrefs 6).drop 3588).take 60
def gblk104 : List Chromogram := ((allPrefs 6).drop 3648).take 196
def gblk105 : List Chromogram := ((allPrefs 6).drop 3844).take 60
def gblk106 : List Chromogram := ((allPrefs 6).drop 3904).take 192

def gblocks : List (List Chromogram) := [gblk0, gblk1, gblk2, gblk3, gblk4, gblk5, gblk6, gblk7, gblk8, gblk9, gblk10, gblk11, gblk12, gblk13, gblk14, gblk15, gblk16, gblk17, gblk18, gblk19, gblk20, gblk21, gblk22, gblk23, gblk24, gblk25, gblk26, gblk27, gblk28, gblk29, gblk30, gblk31, gblk32, gblk33, gblk34, gblk35, gblk36, gblk37, gblk38, gblk39, gblk40, gblk41, gblk42, gblk43, gblk44, gblk45, gblk46, gblk47, gblk48, gblk49, gblk50, gblk51, gblk52, gblk53, gblk54, gblk55, gblk56, gblk57, gblk58, gblk59, gblk60, gblk61, gblk62, gblk63, gblk64, gblk65, gblk66, gblk67, gblk68, gblk69, gblk70, gblk71, gblk72, gblk73, gblk74, gblk75, gblk76, gblk77, gblk78, gblk79, gblk80, gblk81, gblk82, gblk83, gblk84, gblk85, gblk86, gblk87, gblk88, gblk89, gblk90, gblk91, gblk92, gblk93, gblk94, gblk95, gblk96, gblk97, gblk98, gblk99, gblk100, gblk101, gblk102, gblk103, gblk104, gblk105, gblk106]

def tblk0 : List (List Color) := ((allT 4).drop 0).take 2
def tblk1 : List (List Color) := ((allT 4).drop 2).take 2
def tblk2 : List (List Color) := ((allT 4).drop 4).take 2
def tblk3 : List (List Color) := ((allT 4).drop 6).take 2
def tblk4 : List (List Color) := ((allT 4).drop 8).take 2
def tblk5 : List (List Color) := ((allT 4).drop 10).take 2
def tblk6 : List (List Color) := ((allT 4).drop 12).take 2
def tblk7 : List (List Color) := ((allT 4).drop 14).take 2
def tblk8 : List (List Color) := ((allT 4).drop 16).take 2
def tblk9 : List (List Color) := ((allT 4).drop 18).take 2
def tblk10 : List (List Color) := ((allT 4).drop 20).take 2
def tblk11 : List (List Color) := ((allT 4).drop 22).take 2
def tblk12 : List (List Color) := ((allT 4).drop 24).take 2
def tblk13 : List (List Color) := ((allT 4).drop 26).take 2
def tblk14 : List (List Color) := ((allT 4).drop 28).take 2
def tblk15 : List (List Color) := ((allT 4).drop 30).take 2
def tblk16 : List (List Color) := ((allT 4).drop 32).take 2
def tblk17 : List (List Color) := ((allT 4).drop 34).take 2
def tblk18 : List (List Color) := ((allT 4).drop 36).take 2
def tblk19 : List (List Color) := ((allT 4).drop 38).take 2
def tblk20 : List (List Color) := ((allT 4).drop 40).take 2
def tblk21 : List (List Color) := ((allT 4).drop 42).take 2
def tblk22 : List (List Color) := ((allT 4).drop 44).take 2
def tblk23 : List (List Color) := ((allT 4).drop 46).take 2
def tblk24 : List (List Color) := ((allT 4).drop 48).take 2
def tblk25 : List (List Color) := ((allT 4).drop 50).take 2
def tblk26 : List (List Color) := ((allT 4).drop 52).take 2
def tblk27 : List (List Color) := ((allT 4).drop 54).take 2
def tblk28 : List (List Color) := ((allT 4).drop 56).take 2
def tblk29 : List (List Color) := ((allT 4).drop 58).take 2
def tblk30 : List (List Color) := ((allT 4).drop 60).take 2
def tblk31 : List (List Color) := ((allT 4).drop 62).take 2
def tblk32 : List (List Color) := ((allT 4).drop 64).take 2
def tblk33 : List (List Color) := ((allT 4).drop 66).take 2
def tblk34 : List (List Color) := ((allT 4).drop 68).take 2
def tblk35 : List (List Color) := ((allT 4).drop 70).take 2
def tblk36 : List (List Color) := ((allT 4).drop 72).take 2
def tblk37 : List (List Color) := ((allT 4).drop 74).take 2
def tblk38 : List (List Color) := ((allT 4).drop 76).take 2
def tblk39 : List (List Color) := ((allT 4).drop 78).take 2
def tblk40 : List (List Color) := ((allT 4).drop 80).take 1

def tblocks : List (List (List Color)) := [tblk0, tblk1, tblk2, tblk3, tblk4, tblk5, tblk6, tblk7, tblk8, tblk9, tblk10, tblk11, tblk12, tblk13, tblk14, tblk15, tblk16, tblk17, tblk18, tblk19, tblk20, tblk21, tblk22, tblk23, tblk24, tblk25, tblk26, tblk27, tblk28, tblk29, tblk30, tblk31, tblk32, tblk33, tblk34, tblk35, tblk36, tblk37, tblk38, tblk39, tblk40]

end Piece553
end Count
end FourColor
