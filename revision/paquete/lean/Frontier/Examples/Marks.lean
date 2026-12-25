import Frontier.Examples.Parity

namespace Frontier.Parity
open Finset Points

def A : Cells := {3,4,6,8,12,18}
def B : Cells := {3,4,6,8,9,12,18,24,36,72}

def labelsA : ℕ → ℕ
  | 3 => 2
  | 4 => 3
  | 6 => 0
  | 8 => 1
  | 12 => 4
  | 18 => 16
  | _ => 0

def labelsB : ℕ → ℕ
  | 3 => 1
  | 4 => 1
  | 6 => 0
  | 8 => 3
  | 9 => 8
  | 12 => 3
  | 18 => 14
  | 24 => 23
  | 36 => 20
  | 72 => 2
  | _ => 0

theorem marksA : (finalA labelsA).card = 10 := by decide +kernel
theorem marksB : finalB labelsB = {38} := by decide +kernel

theorem memA (a : ℕ → ℕ) (x : ℕ) : x ∈ finalA a ↔ x < 72 ∧ avoids id A a x := by
  simp only [finalA,early,twoRows,binary,expand,remove,mem_filter,mem_range,A,avoids,
    forall_mem_insert,mem_singleton,forall_eq,id_eq,Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 24),
    Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 8),
    Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 24),Nat.mod_mod_of_dvd _ (by decide : 6 ∣ 24),
    Nat.mod_mod_of_dvd _ (by decide : 12 ∣ 24),
    Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 24),Nat.mod_lt _ (by decide : 0 < 24),
    Nat.mod_lt _ (by decide : 0 < 8),Nat.mod_mod]
  tauto

theorem memB (a : ℕ → ℕ) (x : ℕ) : x ∈ finalB a ↔ x < 72 ∧ avoids id B a x := by
  simp only [finalB,early,twoRows,binary,expand,remove,mem_filter,mem_range,B,avoids,
    forall_mem_insert,mem_singleton,forall_eq,id_eq,Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 24),
    Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 8),
    Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 24),Nat.mod_mod_of_dvd _ (by decide : 6 ∣ 24),
    Nat.mod_mod_of_dvd _ (by decide : 12 ∣ 24),
    Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 24),Nat.mod_lt _ (by decide : 0 < 24),
    Nat.mod_lt _ (by decide : 0 < 8),Nat.mod_mod]
  tauto

end Frontier.Parity
