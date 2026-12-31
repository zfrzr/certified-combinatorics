import Stats.SidonRamsey.ClassCheck

/-!
# `[189]` splits into 13 Sidon sets

The test `classCheck` of `Stats/SidonRamsey/ClassCheck.lean` is reduced by the kernel (`decide +kernel`), so no compiled code
is trusted. Since `SR(k)` is the least `n` with `¬ HasSplit n k`, this gives `SR(13) ≥ 190`.

Class sizes: 4x16 + 3x15 + 2x14 + 4x13. The classes are those of `projects/sidon-ramsey-bounds/partitions/n189_k13.txt`.
-/

namespace Stats.SidonRamsey

/-- The 13 classes. -/
def split189 : List (List Nat) := [
  [3, 16, 22, 26, 40, 56, 81, 107, 110, 112, 119, 127, 154, 155, 176, 187],
  [2, 13, 34, 35, 62, 70, 77, 79, 82, 108, 133, 149, 163, 167, 173, 186],
  [1, 6, 39, 54, 57, 64, 65, 99, 111, 130, 139, 143, 160, 166, 180, 182],
  [7, 9, 23, 29, 46, 50, 59, 78, 90, 124, 125, 132, 135, 150, 183, 188],
  [10, 18, 24, 48, 53, 89, 98, 102, 105, 117, 142, 144, 164, 165, 175],
  [12, 17, 19, 52, 60, 69, 80, 83, 96, 122, 134, 152, 156, 171, 181],
  [8, 11, 15, 30, 58, 75, 88, 93, 104, 113, 114, 137, 145, 179, 185],
  [27, 28, 31, 55, 67, 86, 97, 115, 131, 138, 140, 148, 153],
  [32, 36, 37, 49, 51, 73, 84, 91, 94, 100, 123, 161, 169, 189],
  [21, 33, 44, 66, 72, 74, 103, 106, 116, 120, 121, 141, 177, 184],
  [25, 38, 42, 61, 71, 76, 85, 87, 126, 151, 157, 158, 178],
  [4, 20, 41, 43, 63, 68, 92, 118, 128, 159, 162, 170, 174],
  [5, 14, 45, 47, 95, 101, 109, 129, 136, 146, 147, 168, 172]]

/-- `[189]` has a split into 13 Sidon sets. -/
theorem hasSplit_189_13 : HasSplit 189 13 :=
  classCheck_sound (cls := split189) (by decide +kernel)

end Stats.SidonRamsey
