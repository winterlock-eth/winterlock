import Local.Sound
import Local.Suffix
import Local.Verified

namespace Blanc.Lift.Init.Member
open Jaune

theorem suffix_checked {image : ByteArray} {dataBytes : Bytes}
    (imageEq : image.data.toList = code.data.toList ++ dataBytes) :
    Cert.check image cert = true :=
  Cert.check_suffix imageEq (by decide +kernel) cert_check

/-- The suffix supplies runtime bytes and constructor arguments for CODECOPY.
Execution is always in the original full image, including CODESIZE. -/
theorem lifted {s : Sevm} {b d : Devm} {dataBytes : Bytes}
    (imageEq : s.code.data.toList = code.data.toList ++ dataBytes)
    (run : Exec 0 s b (.ok d)) : SProg.Run cert.prog s b d :=
  lift_sound_noExec (suffix_checked imageEq) rfl (progNoExec_of_all (by decide +kernel)) run

end Blanc.Lift.Init.Member
