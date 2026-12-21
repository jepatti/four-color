import FourColor.Count.PieceW1014
import FourColor.Count.Piece1014B
import FourColor.Count.Chunk

namespace FourColor
namespace Count
namespace Piece1014

-- The weight trie, built from the packed weights at elaboration time.
gen_wtree wtreeP := WTree.ofData 10 (unpackW 20 wbits wcount wpacked)

noncomputable def wtP : List Color → ℤ := wtreeP.get

-- The traces the bulk certificate leaves open, as a literal (any tree is sound; coverage is checked).
gen_ctree ktP := planesTree bm (Bulk.knownMask bm bR)

-- The contract tree of the piece, as a literal.
gen_ctree cctP := (contractCtree cfP).getD .empty

def gblk0 : List Chromogram := ((allPrefs 6).drop 0).take 97
def gblk1 : List Chromogram := ((allPrefs 6).drop 97).take 99
def gblk2 : List Chromogram := ((allPrefs 6).drop 196).take 88
def gblk3 : List Chromogram := ((allPrefs 6).drop 284).take 64
def gblk4 : List Chromogram := ((allPrefs 6).drop 348).take 84
def gblk5 : List Chromogram := ((allPrefs 6).drop 432).take 96
def gblk6 : List Chromogram := ((allPrefs 6).drop 528).take 60
def gblk7 : List Chromogram := ((allPrefs 6).drop 588).take 188
def gblk8 : List Chromogram := ((allPrefs 6).drop 776).take 61
def gblk9 : List Chromogram := ((allPrefs 6).drop 837).take 195
def gblk10 : List Chromogram := ((allPrefs 6).drop 1032).take 68
def gblk11 : List Chromogram := ((allPrefs 6).drop 1100).take 60
def gblk12 : List Chromogram := ((allPrefs 6).drop 1160).take 120
def gblk13 : List Chromogram := ((allPrefs 6).drop 1280).take 64
def gblk14 : List Chromogram := ((allPrefs 6).drop 1344).take 69
def gblk15 : List Chromogram := ((allPrefs 6).drop 1413).take 139
def gblk16 : List Chromogram := ((allPrefs 6).drop 1552).take 116
def gblk17 : List Chromogram := ((allPrefs 6).drop 1668).take 188
def gblk18 : List Chromogram := ((allPrefs 6).drop 1856).take 208
def gblk19 : List Chromogram := ((allPrefs 6).drop 2064).take 60
def gblk20 : List Chromogram := ((allPrefs 6).drop 2124).take 116
def gblk21 : List Chromogram := ((allPrefs 6).drop 2240).take 92
def gblk22 : List Chromogram := ((allPrefs 6).drop 2332).take 228
def gblk23 : List Chromogram := ((allPrefs 6).drop 2560).take 288
def gblk24 : List Chromogram := ((allPrefs 6).drop 2848).take 260
def gblk25 : List Chromogram := ((allPrefs 6).drop 3108).take 80
def gblk26 : List Chromogram := ((allPrefs 6).drop 3188).take 144
def gblk27 : List Chromogram := ((allPrefs 6).drop 3332).take 76
def gblk28 : List Chromogram := ((allPrefs 6).drop 3408).take 304
def gblk29 : List Chromogram := ((allPrefs 6).drop 3712).take 384

def gblocks : List (List Chromogram) := [gblk0, gblk1, gblk2, gblk3, gblk4, gblk5, gblk6, gblk7, gblk8, gblk9, gblk10, gblk11, gblk12, gblk13, gblk14, gblk15, gblk16, gblk17, gblk18, gblk19, gblk20, gblk21, gblk22, gblk23, gblk24, gblk25, gblk26, gblk27, gblk28, gblk29]

def tblk0 : List (List Color) := ((allT 4).drop 0).take 6
def tblk1 : List (List Color) := ((allT 4).drop 6).take 6
def tblk2 : List (List Color) := ((allT 4).drop 12).take 6
def tblk3 : List (List Color) := ((allT 4).drop 18).take 6
def tblk4 : List (List Color) := ((allT 4).drop 24).take 6
def tblk5 : List (List Color) := ((allT 4).drop 30).take 6
def tblk6 : List (List Color) := ((allT 4).drop 36).take 6
def tblk7 : List (List Color) := ((allT 4).drop 42).take 6
def tblk8 : List (List Color) := ((allT 4).drop 48).take 6
def tblk9 : List (List Color) := ((allT 4).drop 54).take 6
def tblk10 : List (List Color) := ((allT 4).drop 60).take 6
def tblk11 : List (List Color) := ((allT 4).drop 66).take 6
def tblk12 : List (List Color) := ((allT 4).drop 72).take 6
def tblk13 : List (List Color) := ((allT 4).drop 78).take 3

def tblocks : List (List (List Color)) := [tblk0, tblk1, tblk2, tblk3, tblk4, tblk5, tblk6, tblk7, tblk8, tblk9, tblk10, tblk11, tblk12, tblk13]

end Piece1014
end Count
end FourColor
