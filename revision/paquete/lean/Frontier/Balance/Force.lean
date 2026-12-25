import Frontier.Balance.Scheme

/-! Any positive profile of least volume can be singled out up to
permutation, using only new independent factors, all arbitrarily large. -/
namespace Frontier.Balance
open Finset
open scoped Classical
noncomputable section
open Reserve Real
variable {J : Type} [Fintype J] [Nonempty J] {k B : ℕ}
variable {A : Finset (J → ℕ)} {v : J → ℕ}

def Wins (A : Finset (J → ℕ)) (v : J → ℕ) (s : Finset ℕ) (a : ℕ → J) :=
  ∀ u ∈ A, ∀ b : ℕ → J, cost s u b ≤ cost s v a →
    ∃ e : J ≃ J, (∀ i, u (e i) = v i) ∧ (∀ p ∈ s, b p = e (a p))

theorem force_aux (hv : ∀ i, 0 < v i) (hu : ∀ u ∈ A, ∀ i, 0 < u i)
    (hmin : ∀ u ∈ A, ∏ i, v i ≤ ∏ i, u i)
    (hk : 1 ≤ k) (hb : 0 < B) (h₂ : 2 ∣ B) (hn : ∀ i, v i ∣ B)
    (hm : ∀ u ∈ A, ∀ i, u i ∣ B) :
    ∃ (s : Finset ℕ) (a : ℕ → J), Allowed k B s ∧ s.Nonempty ∧ Wins A v s a := by
  obtain ⟨R,hR⟩ := pool
  obtain ⟨C⟩ := chart J
  obtain ⟨η,X,h⟩ := room C hR.saved k
  obtain ⟨S,r,s,a,N,rfl,he,hs,hx,hr,_,hl⟩ := (game h hR.start hv hk hb h₂ hu).clean
  have hc := (h.limit hs hx).trans h.small
  refine ⟨s,a,hl.toAllowed,?_,?_⟩
  · by_contra! hne
    let i : J := Classical.arbitrary _
    have hi := hr.bound hs i
    have hh := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1/2)
    rw [log_div (by norm_num) (by norm_num),log_one] at hh
    rw [hne,raw,amount,sum_empty,sub_zero] at hi
    have hv' : (1:ℝ) ≤ v i := by exact_mod_cast hv i
    linarith [log_le_log (by norm_num : (0:ℝ) < 2) (show (2:ℝ) ≤ 2*v i by linarith)]
  intro u hz b hw
  apply recover_all hl.toAllowed (hu u hz) hv (hm u hz) hn
  by_contra! hp
  have hg := hr.near hs (by linarith) (mass_le (hu u hz) hv (hmin u hz))
    (cost_le hl.indep (hu u hz) hv hw)
  have he' := (mem_zone (s := s) (A := A)).mpr ⟨hg,hp,u,hz,b,rfl⟩
  rw [← he] at he'
  exact notMem_empty _ he'

theorem force (hv : ∀ i, 0 < v i) (hu : ∀ u ∈ A, ∀ i, 0 < u i)
    (hmin : ∀ u ∈ A, ∏ i, v i ≤ ∏ i, u i)
    (k : ℕ) (hb : 0 < B) :
    ∃ (s : Finset ℕ) (a : ℕ → J), Allowed k B s ∧ s.Nonempty ∧ Wins A v s a := by
  let D := 2 * B * (∏ i, v i) * (∏ u ∈ A, ∏ i, u i)
  have hd : 0 < D := mul_pos
    (mul_pos (by positivity) (prod_pos (fun i _ => hv i)))
    (prod_pos (fun u h => prod_pos (fun i _ => hu u h i)))
  have ht : 2 * B ∣ D := (dvd_mul_right _ _).trans (dvd_mul_right _ _)
  have hn : ∀ i, v i ∣ D := fun i =>
    (dvd_prod_of_mem v (mem_univ i)).trans ((dvd_mul_left _ _).trans (dvd_mul_right _ _))
  have hm : ∀ u ∈ A, ∀ i, u i ∣ D := fun u h i =>
    (dvd_prod_of_mem u (mem_univ i)).trans ((dvd_prod_of_mem (fun v => ∏ i, v i) h).trans (dvd_mul_left _ _))
  obtain ⟨s,a,ha,hs,hh⟩ := force_aux hv hu hmin (Nat.succ_pos k) hd
    ((dvd_mul_right _ _).trans ht) hn hm
  refine ⟨s,a,⟨ha.indep,?_⟩,hs,hh⟩
  intro p hp
  exact ⟨(Nat.lt_succ_self _).trans (ha.fresh p hp).1,
    (ha.fresh p hp).2.of_dvd_right ((dvd_mul_left _ _).trans ht)⟩

end
end Frontier.Balance
