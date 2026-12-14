import Flat.Local.Model

/-! Emit one byte for each admissible combination of nonempty rights and
scope. Each bit is the reference decision for one correctly formed edit. -/
open Flat

def rights (mask : Nat) (scope : Scope) : Rights :=
  ⟨mask.testBit 0,mask.testBit 1,mask.testBit 2,mask.testBit 3,mask.testBit 4,scope,mask.testBit 5⟩

def decisions (mask : Nat) (scope : Scope) : Nat :=
  let actor : Credential := ⟨.reusable 1 11,rights mask scope⟩
  let rotated : Credential := ⟨.reusable 1 12,actor.rights⟩
  let changed : Credential := ⟨.reusable 1 12,{actor.rights with msg := !actor.rights.msg}⟩
  let tree := fun account => Credential.mk (.wots 2 13 1 3) (payment ⟨1,account⟩)
  let empty : Local.Group := ⟨0,[]⟩
  let first := empty.put 0 (some actor)
  let group := first.put 2 (some rotated)
  let book := fun g => if g = 1 then group else empty
  let test := fun g id next => Local.permission actor
    ⟨1,0,first,g,.set (book g) id next⟩
  let cases := [test 1 0 (some rotated),test 1 0 (some changed),test 1 1 (some rotated),
    test 1 1 (some (tree 567)),test 1 1 (some (tree 4)),test 1 2 (some (tree 567)),
    test 2 1 (some (tree 567)),test 1 2 none]
  cases.foldr (fun b n => n * 2 + b.toNat) 0

def main : IO Unit := do
  for scope in [Scope.all,Scope.one ⟨1,567⟩] do
    for mask in [1:33] do
      if scope = .all || (!mask.testBit 0 && !mask.testBit 5) then
        let v := decisions mask scope
        for digit in [v / 16,v % 16] do
          IO.print (Char.ofNat (if digit < 10 then 48 + digit else 87 + digit))
  IO.println ""
