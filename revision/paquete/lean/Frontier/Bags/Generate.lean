import Frontier.Bags.Code

/-! A bounded list for each bag, independent of all scores and
of the original moduli once the two alphabet bounds are known. -/
namespace Frontier.Bags
open Finset Sieve
open scoped Classical
noncomputable section

variable {I : Type*} {n a b c : I → ℕ} {S A B U V : Finset I}
variable {F K : Finset (Finset I)} {i j : I} {d r p q t h w : ℕ}

abbrev Book (S : Finset I) (r h : ℕ) := ↥r.primesLE → Notes ↥S r h

def write (S : Finset I) (r h : ℕ) (a : I → ℕ) : Book S r h :=
  fun p => record (Nat.mem_primesLE.mp p.property).2.pos (Nat.mem_primesLE.mp p.property).1 h
    (fun i : ↥S => a i)

def localWord (z : Book S r h) (i : ↥S) (p : ℕ) :=
  if hp : p ∈ r.primesLE then value p (z ⟨p,hp⟩) i else 0

def combine (z : Book S r h) (i : ↥S) :=
  Nat.chineseRemainderOfFinset (localWord z i) (fun p => p^h) r.primesLE
    (fun _ hp => pow_ne_zero _ (Nat.mem_primesLE.mp hp).2.ne_zero)
    (fun _ ha _ hb hab => Nat.Coprime.pow _ _
      ((Nat.coprime_primes (Nat.mem_primesLE.mp ha).2 (Nat.mem_primesLE.mp hb).2).mpr hab))

def decode (z : Book S r h) (i : I) := if hi : i ∈ S then (combine z ⟨i,hi⟩).val else 0

def generate (S : Finset I) (r h : ℕ) := (univ : Finset (Book S r h)).toList.map decode

theorem decoded (z : Book S r h) (hi : i ∈ S) (hp : p ∈ r.primesLE) (ht : t ≤ h) :
    decode z i ≡ value p (z ⟨p,hp⟩) ⟨i,hi⟩ [MOD p^t] := by
  rw [decode,dite_eq_left hi]
  have hh := (combine z ⟨i,hi⟩).property p hp
  rw [localWord,dite_eq_left hp] at hh
  exact hh.of_dvd (pow_dvd_pow _ ht)

theorem encoded (S : Finset I) (r h : ℕ) (a : I → ℕ) :
    Equal (Sieve.alphabet r h) S a (decode (write S r h a)) := by
  intro i hi j hj d hd _
  apply all_powers _ hd
  intro p hp t ht
  have ha := decoded (write S r h a) hi hp ht
  have hb := decoded (write S r h a) hj hp ht
  have he := faithful (Nat.mem_primesLE.mp hp).2.pos (Nat.mem_primesLE.mp hp).1
    (fun i : ↥S => a i) ⟨i,hi⟩ ⟨j,hj⟩ ht
  exact ⟨fun h₁ => ha.trans ((he.mp h₁).trans hb.symm),
    fun h₁ => he.mpr (ha.symm.trans (h₁.trans hb))⟩

theorem available (S : Finset I) (r h : ℕ) (a : I → ℕ) :
    ∃ b ∈ generate S r h, Equal (Sieve.alphabet r h) S a b :=
  ⟨_,List.mem_map.mpr ⟨write S r h a,mem_toList.mpr (mem_univ _),rfl⟩,encoded S r h a⟩

def places (m r h : ℕ) := ((h+1) * (r+1)^m)^(m*m*r.primesLE.card)

theorem size (S : Finset I) (r h : ℕ) :
    (generate S r h).length = places S.card r h := by
  simp only [generate,List.length_map,length_toList,card_univ,Book,Notes,
    Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,places,pow_mul]

end
end Frontier.Bags
