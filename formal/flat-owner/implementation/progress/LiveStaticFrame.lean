import OwnerEvm.FwdCall

namespace Blanc.Lift.FlatSafeOwner.Live
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false

/-- Environment of an ordinary, nondelegated static child.
The caller supplies the code and address. The matching storage condition
and gas bounds are supplied separately. -/
structure StaticFrame (s : Sevm) (code : ByteArray) (addr : Adr) (input : Bytes)
    (msg : Msg) : Prop where
  rules : msg.benv.stat = s.benvStat
  transaction : msg.tenv.stat = s.tenvStat
  caller : msg.caller = s.currentTarget
  target : msg.target = some addr
  current : msg.currentTarget = addr
  codeAddress : msg.codeAddress = some addr
  code : msg.code = code
  data : msg.data = input
  depth : msg.depth = s.depth-1
  static : msg.isStatic = true
  value : msg.value = 0
  regular : msg.disablePrecompiles = false

end Blanc.Lift.FlatSafeOwner.Live
