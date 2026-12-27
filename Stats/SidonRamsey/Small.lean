import Stats.SidonRamsey.Root
import Stats.SidonRamsey.Data.N8K2
import Stats.SidonRamsey.Data.N15K3

/-!
# Small cases checked by the kernel

`check_sound` turns a passing run of the checker on a packing trace into `¬ HasSplit n k`.
The run itself is reduced by the kernel (`decide +kernel`); no compiled code is trusted.
-/

namespace Stats.SidonRamsey

/-- `[1, 8]` has no split into two Sidon sets. -/
theorem no_split_8_2 : ¬ HasSplit 8 2 :=
  check_sound (M := 4) (refl := N8K2.refl) (data := N8K2.data) (by decide +kernel)

set_option maxHeartbeats 0 in
/-- `[1, 15]` has no split into three Sidon sets. -/
theorem no_split_15_3 : ¬ HasSplit 15 3 :=
  check_sound (M := 5) (refl := N15K3.refl) (data := N15K3.data) (by decide +kernel)

end Stats.SidonRamsey
