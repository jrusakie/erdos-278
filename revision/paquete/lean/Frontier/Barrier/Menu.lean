import Frontier.Barrier.Width
import Frontier.Observe

/-! The lower bound applies also to fixed menus of attainable vectors.
The ordinary tree table is an example of a sufficient menu. -/
namespace Frontier.Barrier
open Finset
open scoped Classical
noncomputable section

def Best (s : Finset ℕ) (y : ℕ → ℕ) :=
  ∀ z, (clear row s y).card ≤ (clear row s z).card

def Serves (s : Finset ℕ) (U : Finset Vector) :=
  ∀ q, Allowed s q → ∃ y, Best (insert q s) y ∧ profile row s 2 y ∈ U

variable {m R q : ℕ} {s : Finset ℕ}

theorem improves (ha : Allowed s q) {x y : ℕ → ℕ}
    (h : Below 2 (profile row s 2 x) (profile row s 2 y)) :
    (clear row (insert q s) (stitch s x y)).card ≤ (clear row (insert q s) y).card := by
  have he : Disjoint s {q} := disjoint_singleton_right.mpr ha.2.1
  have hh (a : ℕ → ℕ) := observe_glue pos he a y
  have hy : stitch s y y = y := by funext i; simp [stitch]
  have heq : insert q s = s ∪ {q} := by ext; simp
  have hv := hh y
  rw [hy] at hv
  rw [heq,clear_size,clear_size,hh x,hv]
  simp only [span_one,ha.2.2.2.2,observe]
  apply sum_le_sum
  intro z _
  split
  · exact h _ (Nat.mod_lt _ (by decide))
  · exact le_rfl

theorem serves_labels {U : Finset Vector} (h : Serves s U) :
    ∃ M, Ready s M ∧ M.card ≤ U.card := by
  let f (v : Vector) := if hv : ∃ a, profile row s 2 a = v then hv.choose else (fun _ => 0)
  refine ⟨U.image f,?_,card_image_le⟩
  intro q hq
  obtain ⟨y,hy,hv⟩ := h q hq
  let v := profile row s 2 y
  have ha : ∃ a, profile row s 2 a = v := ⟨y,rfl⟩
  have hf : profile row s 2 (f v) = v := by
    unfold f
    rw [dite_eq_left ha]
    exact ha.choose_spec
  refine ⟨f v,mem_image_of_mem _ hv,stitch s (f v) y,
    fun p hp => by simp [stitch,hp],fun z => ?_⟩
  exact le_trans (improves hq (by rw [hf]; exact fun _ _ => le_rfl)) (hy z)

theorem table_serves {T : Plan ℕ} (ht : T.Valid) (hs : T.rows = s) (hn : s.Nonempty) :
    Serves s ((table row T 2).toFinset.image Entry.vec) := by
  intro q hq
  let t := insert q s
  let L := Plan.ofList t.toList
  have hv : L.Valid := Plan.ofList_valid _ (nodup_toList _)
  have he : L.rows = insert q s := by simp [L,t]
  obtain ⟨heq,hb⟩ := root_optimal pos L hv
  rw [he] at heq hb
  let y := witness row L
  have hy : Best (insert q s) y := by
    intro z
    rw [clear_size,clear_size,show profile row (insert q s) 1 y 0 = _ from heq]
    exact hb z
  have hd : 2 ∣ spanOf row T.rows := hs.symm ▸ even_period hn
  obtain ⟨x,hx,hb⟩ := complete pos T hd y
  have hr := sound pos T ht hd hx
  rw [hs] at hr hb
  rw [hr] at hb
  refine ⟨stitch s x.lab y,fun z => (improves hq hb).trans (hy z),?_⟩
  refine mem_image.mpr ⟨x,List.mem_toFinset.mpr hx,hr.trans ?_⟩
  exact agree row s (fun i hi => (ite_eq_left hi).symm) _

theorem profile_barrier (m : ℕ) (hm : 0 < m) :
    ∃ s : Finset ℕ, s.card = m ∧
      (∀ p ∈ s, p.Prime ∧ p ≤ bound m) ∧
      (∃ q, Allowed s q) ∧
      (∀ U, Serves s U → 2^m ≤ 2*U.card) ∧
      (∀ T : Plan ℕ, T.Valid → T.rows = s → 2^m ≤ 2*(table row T 2).length) := by
  obtain ⟨s,hc,hp,hq,hb⟩ := exponential m hm
  have hh (U) (h : Serves s U) : 2^m ≤ 2*U.card := by
    obtain ⟨M,hM,he⟩ := serves_labels h
    exact (hb M hM).trans (Nat.mul_le_mul_left 2 he)
  refine ⟨s,hc,hp,hq,hh,fun T hv he => ?_⟩
  have hn : s.Nonempty := card_pos.mp (hc ▸ hm)
  exact (hh _ (table_serves hv he hn)).trans (Nat.mul_le_mul_left _
    (card_image_le.trans (List.toFinset_card_le _)))

end
end Frontier.Barrier
