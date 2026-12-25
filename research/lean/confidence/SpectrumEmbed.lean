import SpectrumGrid
import SpectrumUniform

/-!
# Embedding weighted systems into either price convention
-/
namespace Flagship.Containers.Routing.Precision.Spectrum
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v} [DecidableEq I]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {i j k d m n h r : ℕ}

open Half

theorem embed_grid [Fintype V] (hw : ∀ v, 0 ≤ w v) (hr : ranked H univ r)
    (hc : Costly H w T) (ht : 0 < t) (hT : 0 < T)
    (hq : 0 < q) (strict : Bool) :
    survive H univ (grid w q) t ≤ worst r T t strict := by
  obtain ⟨m,hm,Z,he⟩ := realize_grid w q
  rw [←he,←quote_law hm]
  have hr' : ranked (blow H m) (univ ×ˢ univ) r := fun _ h => within h hr
  refine embed_uniform (rank_inside hr' Z) ht hT hq ?_ strict
  apply lower (fun _ => hq)
  intro J hj
  obtain ⟨G,hg,hg',_⟩ := Half.attained hr.base w
  have hl := Half.mono hr.base hw (u:=quote q Z)
    (fun v => by rw [he]; exact (grid_bounds hw hq v).1)
  have h₁ := hc G (to_hits hg)
  rw [hg'] at h₁
  simpa only [Fragments.price,Routing.bill,prod_const] using
    (h₁.trans hl).trans (Half.projected hm hr.base hq.le hj)

open Filter Topology

theorem embed [Fintype V] (hw : ∀ v, 0 ≤ w v) (hr : ranked H univ r)
    (hc : Costly H w T) (ht : 0 < t) (hT : 0 < T) (strict : Bool) :
    survive H univ w t ≤ worst r T t strict := by
  have := nhdsWithin_Ioi_neBot (le_refl (0:ℝ))
  refine le_of_tendsto ((continuous_survive H univ t).continuousAt.tendsto.comp
    (grid_tends hw)) ?_
  filter_upwards [self_mem_nhdsWithin] with q hq using embed_grid hw hr hc ht hT hq strict

end
end Flagship.Containers.Routing.Precision.Spectrum
