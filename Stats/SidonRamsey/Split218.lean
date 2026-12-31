import Stats.SidonRamsey.ClassCheck

/-!
# `[218]` splits into 14 Sidon sets

The test `classCheck` of `Stats/SidonRamsey/ClassCheck.lean` is reduced by the kernel (`decide +kernel`), so no compiled code
is trusted. Since `SR(k)` is the least `n` with `¬ HasSplit n k`, this gives `SR(14) ≥ 219`.

Class sizes: 2x18 + 2x17 + 2x16 + 4x15 + 4x14. The classes are those of `projects/sidon-ramsey-bounds/partitions/n218_k14.txt`.
-/

namespace Stats.SidonRamsey

/-- The 14 classes. -/
def split218 : List (List Nat) := [
  [1, 3, 11, 23, 54, 57, 83, 84, 90, 99, 131, 149, 154, 168, 189, 193, 206, 217],
  [2, 13, 26, 30, 51, 65, 70, 88, 120, 129, 135, 136, 162, 165, 196, 208, 216, 218],
  [4, 5, 8, 19, 39, 46, 79, 89, 98, 115, 137, 143, 145, 161, 166, 198, 210],
  [9, 21, 53, 58, 74, 76, 82, 104, 121, 130, 140, 173, 180, 200, 211, 214, 215],
  [17, 28, 49, 50, 77, 85, 92, 94, 97, 123, 148, 164, 178, 182, 188, 201],
  [18, 31, 37, 41, 55, 71, 96, 122, 125, 127, 134, 142, 169, 170, 191, 202],
  [38, 44, 60, 62, 67, 81, 101, 111, 114, 126, 172, 176, 203, 204, 212],
  [7, 15, 16, 43, 47, 93, 105, 108, 118, 138, 152, 157, 159, 175, 181],
  [12, 14, 29, 32, 61, 68, 102, 103, 133, 146, 155, 160, 171, 179, 183],
  [36, 40, 48, 59, 64, 73, 86, 116, 117, 151, 158, 187, 190, 205, 207],
  [6, 22, 52, 72, 78, 80, 109, 113, 132, 156, 177, 194, 195, 209],
  [10, 24, 25, 42, 63, 87, 106, 110, 139, 141, 147, 167, 197, 213],
  [20, 34, 66, 69, 91, 100, 107, 124, 144, 163, 174, 184, 186, 192],
  [27, 33, 35, 45, 56, 75, 95, 112, 119, 128, 150, 153, 185, 199]]

/-- `[218]` has a split into 14 Sidon sets. -/
theorem hasSplit_218_14 : HasSplit 218 14 :=
  classCheck_sound (cls := split218) (by decide +kernel)

end Stats.SidonRamsey
