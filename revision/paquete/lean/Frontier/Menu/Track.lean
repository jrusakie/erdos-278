import Frontier.Menu.Generic

/-! Follow a price comparison with a prescribed incoming relabelling.
Each application also controls every zero test of its source. -/
namespace Frontier.Menu
open Finset Relabel Separation
open scoped Classical
noncomputable section
variable {d : ℕ} {u v z : Vector} {φ ψ : Ink} {U : Set Vector}

theorem self (d : ℕ) (u : Vector) : Accepts d u u Prod.snd :=
  fun _ h => (mem_filter.mp h).2

theorem chain (hd : 0 < d) (h : Accepts d v u φ) (k : Accepts d u z ψ) :
    Accepts d v z (ψ ∘ remark φ) := by
  intro T hT
  rw [← response_remark]
  apply k
  apply mem_filter.mpr
  rw [response_base]
  exact ⟨(mem_catalogue hd).mpr (legal_remark ((mem_catalogue hd).mp (mem_filter.mp hT).1) φ),
    h _ hT⟩

theorem step (hd : 0 < d) (h : PriceLe d U u) (w : Pattern d → ℕ) (φ : Ink) :
    ∃ z ∈ U, ∃ ψ : Ink, Accepts d u z ψ ∧
      dot w (column d z (ψ ∘ remark φ)) ≤ dot w (column d u φ) := by
  let s := univ.sigma fun t : Pattern d => range (w t)
  let T (a : (t : Pattern d) × ℕ) := a.1.val.image (remark φ)
  obtain ⟨z,hz,ψ,hψ,ha⟩ := force hd h s T (fun i _ =>
    legal_remark ((mem_catalogue hd).mp i.1.property) φ)
  refine ⟨z,hz,ψ,hψ,?_⟩
  have he (v : Vector) (f : Ink) :
      (∑ i ∈ s, response d v f (T i)) =
        ∑ t, w t * response d v f (t.val.image (remark φ)) := by
    unfold s T
    rw [sum_sigma]
    simp
  rw [he,he] at ha
  simp_rw [response_base,response_remark] at ha
  exact ha

end
end Frontier.Menu
