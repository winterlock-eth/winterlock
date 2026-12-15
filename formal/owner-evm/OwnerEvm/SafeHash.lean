import OwnerEvm.Norm

namespace OwnerEvm

/-! ## What Safe hashes -/

/-- keccak256("EIP712Domain(uint256 chainId,address verifyingContract)") -/
def DOMAIN_TYPEHASH : Nat := 0x47e79534a245952e8b16893a336b85a3d9ea9fa8c573f3d803afb92a79469218
/-- Safe's type hash of `SafeTx`. -/
def SAFE_TX_TYPEHASH : Nat := 0xbb8310d486368db6bd6f849402fdd73ad53d316b5a4b2644ad6efe0f941286d8
/-- Safe's type hash of `SafeMessage`. -/
def SAFE_MSG_TYPEHASH : Nat := 0x60b3cbf8b4a223d68d641b3b6ddf9a298e7f33710cf3d3a9d1146b5a6150fbca

/-- EIP-712: `0x1901`, the Safe's domain separator on this chain, the struct hash. -/
def eip712 (chain safe structHash : Nat) : Nat :=
  Hk (be 2 0x1901 ++ be 32 (Hk (be 32 DOMAIN_TYPEHASH ++ be 32 chain ++ be 32 safe)) ++ be 32 structHash)

/-- Safe's hash of a transaction: `fields` are the nine words before the nonce (to, value, the data's hash,
operation, safeTxGas, baseGas, gasPrice, gasToken, refundReceiver), 288 bytes. -/
def safeTxHash (chain safe : Nat) (fields : List Nat) (nonce : Nat) : Nat :=
  eip712 chain safe (Hk (be 32 SAFE_TX_TYPEHASH ++ fields ++ be 32 nonce))

/-- Safe's hash of a message whose keccak256 is `m`. -/
def safeMessageHash (chain safe m : Nat) : Nat :=
  eip712 chain safe (Hk (be 32 SAFE_MSG_TYPEHASH ++ be 32 m))

end OwnerEvm
