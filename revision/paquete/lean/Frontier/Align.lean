import Frontier.Coordinates
import Frontier.Statement

/-! The equal-residue inequality by compression of one prime digit at a
time. This proves the numerical part of the Rogers/Simpson theorem
needed here. All rows retain their indices, even after division. -/
namespace Frontier
open Finset CongruenceCovering
open scoped Classical
noncomputable section

variable {I : Type*}

def rest (n : I → ℕ) (d : ℕ) (i : I) := n i / (n i).gcd d

def slice (n : I → ℕ) (s : Finset I) (d : ℕ) (a : I → ℕ) (x : ℕ) :=
  s.filter (fun i => x ≡ a i [MOD (n i).gcd d])

theorem rest_dvd {n d q : ℕ} (hd : d ∣ q) (hn : n ∣ q) :
    n / n.gcd d ∣ q / d := by
  rw [Nat.dvd_div_iff_mul_dvd hd, ← Nat.mul_div_assoc _ (Nat.gcd_dvd_left n d),
    Nat.mul_comm, ← Nat.lcm_eq_mul_div]
  exact Nat.lcm_dvd hn hd

def hit (n : I → ℕ) (s : Finset I) (a : I → ℕ) (x : ℕ) :=
  if ∃ i ∈ s, x ≡ a i [MOD n i] then 1 else 0

def coveredSum (q : ℕ) (n : I → ℕ) (s : Finset I) (a : I → ℕ) :=
  ∑ x ∈ range q, hit n s a x

theorem packed_hits {n : I → ℕ} {s : Finset I} {d q : ℕ} (hq : 0 < q)
    (hd : d ∣ q) (hn : ∀ i ∈ s, n i ∣ q) (a b c : I → ℕ)
    (h : ∀ i, pack q d (b i) (c i) = a i % q) (x z : ℕ) :
    hit n s a (pack q d x z) =
    hit (rest n d) (slice n s d b x) c z := by
  unfold hit slice rest
  apply if_congr _ rfl rfl
  simp only [mem_filter, and_assoc]
  refine exists_congr fun i => and_congr_right (fun hi => ?_)
  have he : pack q d (b i) (c i) ≡ a i [MOD n i] := by
    rw [h]
    exact (Nat.mod_modEq _ _).of_dvd (hn i hi)
  rw [show pack q d x z ≡ a i [MOD n i] ↔ pack q d x z ≡ pack q d (b i) (c i) [MOD n i]
    from ⟨fun h' => h'.trans he.symm, fun h' => h'.trans he⟩, pack_iff hq hd (hn i hi)]

theorem compressed_digit {n m : I → ℕ} (s : Finset I) {p : ℕ} (hp : Nat.Prime p)
    (a b : I → ℕ) {c : ℕ} (hc : c < p) (z : ℕ) :
    (∑ x ∈ range p, hit m (slice n s p (fun _ => c) x) b z) ≤
      ∑ x ∈ range p, hit m (slice n s p a x) b z := by
  by_cases hall : ∃ i ∈ s, (n i).gcd p = 1 ∧ z ≡ b i [MOD m i]
  · obtain ⟨i,hi,he,hz⟩ := hall
    apply sum_le_sum
    intro x _
    have ht : ∃ j ∈ slice n s p a x, z ≡ b j [MOD m j] :=
      ⟨i, mem_filter.mpr ⟨hi, by rw [he]; exact Nat.modEq_one⟩, hz⟩
    rw [hit, hit, ite_eq_left ht]
    split <;> decide
  · rw [sum_eq_single_of_mem c (mem_range.mpr hc)]
    · unfold hit
      split
      · next h =>
        obtain ⟨i,hi,hz⟩ := h
        have hmem : a i % p ∈ range p := mem_range.mpr (Nat.mod_lt _ hp.pos)
        apply le_trans _ (single_le_sum (f := fun x =>
          if ∃ j ∈ slice n s p a x, z ≡ b j [MOD m j] then 1 else 0)
          (fun _ _ => Nat.zero_le _) hmem)
        have ht : ∃ j ∈ slice n s p a (a i % p), z ≡ b j [MOD m j] :=
          ⟨i, mem_filter.mpr ⟨(mem_filter.mp hi).1,
            (Nat.mod_modEq _ _).of_dvd (Nat.gcd_dvd_right _ _)⟩, hz⟩
        exact (ite_eq_left ht).symm.le
      · exact Nat.zero_le _
    · intro x hx hxc
      apply ite_eq_right
      rintro ⟨i,hi,hz⟩
      obtain ⟨hi,he⟩ := mem_filter.mp hi
      rcases hp.eq_one_or_self_of_dvd _ (Nat.gcd_dvd_right (n i) p) with hl | hr
      · exact hall ⟨i,hi,hl,hz⟩
      · rw [hr] at he
        exact hxc (he.eq_of_lt_of_lt (mem_range.mp hx) hc)

theorem aligned_sum (q : ℕ) (hq : 0 < q) (n : I → ℕ) (s : Finset I)
    (hn : ∀ i ∈ s, n i ∣ q) (a : I → ℕ) (c : ℕ) :
    coveredSum q n s (fun _ => c) ≤ coveredSum q n s a := by
  induction q using Nat.strong_induction_on generalizing s n a c
  · rename_i q ih
    by_cases hq1 : q = 1
    · have h (i : I) (hi : i ∈ s) : n i = 1 := Nat.dvd_one.mp (hq1 ▸ hn i hi)
      apply sum_le_sum
      intro x _
      apply le_of_eq
      unfold hit
      apply if_congr _ rfl rfl
      exact exists_congr fun i => and_congr_right (fun hi => by rw [h i hi]; simp [Nat.modEq_one])
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hq1
    have hm := Nat.div_pos (Nat.le_of_dvd hq hd) hp.pos
    obtain ⟨w,_,hw⟩ := pack_repr hq hd c
    choose b _ hb using fun i => pack_repr hq hd (a i)
    let u : I → ℕ := fun _ => c % p
    let v : I → ℕ := fun i => a i % p
    let m := rest n p
    unfold coveredSum
    rw [pack_sum hq hd, pack_sum hq hd]
    simp only [packed_hits hq hd hn (fun _ => c) u (fun _ => w) (fun _ => hw),
      packed_hits hq hd hn a v b hb]
    apply le_trans (b := ∑ z ∈ range (q / p), ∑ x ∈ range p,
      hit m (slice n s p u x) b z)
    · rw [sum_comm, sum_comm (s := range (q / p))]
      apply sum_le_sum
      intro x _
      exact ih _ (Nat.div_lt_self hq hp.one_lt) hm m _ (fun i hi =>
        rest_dvd hd (hn i (mem_filter.mp hi).1)) b w
    · exact sum_le_sum fun z _ => compressed_digit s hp v b (Nat.mod_lt c hp.pos) z

variable [Fintype I]

def repInt (q : ℕ) (x : ℤ) := (x % (q : ℤ)).toNat

theorem count_sum {n : I → ℕ} (hn : ∀ i, 0 < n i) (a : I → ℤ) :
    count n a = coveredSum (period n) n univ (fun i => repInt (period n) (a i)) := by
  have hp : 0 < period n := span_pos hn univ
  unfold count tally coveredSum
  rw [card_filter]
  apply sum_congr rfl
  intro x _
  unfold hit
  apply if_congr _ rfl rfl
  simp only [Covered, mem_univ, true_and, ← Int.natCast_modEq_iff]
  apply exists_congr
  intro i
  have hd : (n i : ℤ) ∣ (period n : ℤ) :=
    Int.natCast_dvd_natCast.mpr (dvd_lcm (mem_univ i))
  have he : (repInt (period n) (a i) : ℤ) ≡ a i [ZMOD n i] := by
    rw [repInt, Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.natCast_ne_zero.mpr hp.ne'))]
    exact (Int.mod_modEq _ _).of_dvd hd
  exact ⟨fun h => h.trans he.symm, fun h => h.trans he⟩

theorem common_le {n : I → ℕ} (hn : ∀ i, 0 < n i) (a : I → ℤ) (c : ℤ) :
    dens n (fun _ => c) ≤ dens n a := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  rw [count_sum hn, count_sum hn]
  exact aligned_sum _ (span_pos hn univ) n _ (fun _ hi => dvd_lcm hi) _ _

end
end Frontier
