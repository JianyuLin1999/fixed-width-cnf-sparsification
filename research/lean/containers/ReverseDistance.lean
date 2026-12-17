import StarThinning

/-!
# The reverse comparison by thinning a larger sample
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}
variable {m i j : ℕ} {X D Z : Finset V} {u : ℝ}


omit [DecidableEq V] in
theorem lower_exponential (ha : 0 ≤ a) (W : Finset V) (f : Finset V → ℝ) (c : ℝ) :
    Real.exp (c*law W a f) ≤ law W a (fun X => Real.exp (c*f X)) := by
  let z := c*law W a f
  have ht X : (Real.exp z*(1-z))*1 + (Real.exp z*c)*f X ≤ Real.exp (c*f X) := by
    have hh := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (c*f X-z)) (Real.exp_pos z).le
    rw [←Real.exp_add,add_sub_cancel] at hh
    linarith
  have hh := law_mono (W := W) (f := fun X => (Real.exp z*(1-z))*1 + (Real.exp z*c)*f X)
    ha (fun X _ => ht X)
  rw [law_pair _ _ _ _ (fun _ => 1),law_const] at hh
  exact le_trans (le_of_eq (by unfold z; ring)) hh

theorem no_repair (hb : Based H W) (hb' : 0 ≤ b) (X : Finset V) :
    Real.exp (-b * edits H X) ≤ law X b (okay H) := by
  obtain ⟨I,hi,he⟩ := clean_exists hb X
  rw [edits,←he,mul_comm,←absent_law sdiff_subset]
  refine law_mono hb' fun Y hy => ?_
  by_cases hs : Disjoint (X \ I) Y
  · have hu : Y ⊆ I := by
      intro v hv
      by_contra ht
      exact disjoint_left.mp hs (mem_sdiff.mpr ⟨hy hv,ht⟩) hv
    have hl : Legal H Y := fun E hm he => hi E hm (he.trans hu)
    simp [absent,hs,okay,hl]
  · rw [absent,if_neg hs,okay]
    split <;> norm_num

theorem thin_loss (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 ≤ u)
    (he : chance u = chance a * chance b) (hh : Based H W) :
    loss (odds u) H W ≤ b * law W a (edits H) := by
  obtain ⟨_,hp'⟩ := log_okay (fun E h => (hh E h).1) hu W
  have ht := (lower_exponential ha W (edits H) (-b)).trans
    (law_mono ha (fun X _ => no_repair hh hb X))
  rw [law_thin he] at ht
  have hl := Real.log_le_log (Real.exp_pos _) ht
  rw [Real.log_exp,hp'] at hl
  linarith

theorem reverse_clean (ha : 0 ≤ a) (hh : Based H W) :
    loss (odds a) H W ≤ Real.log (1+Real.exp a) * law W (2*a) (edits H) := by
  have hp : 0 < 1+Real.exp a := by positivity
  refine thin_loss (by positivity) (Real.log_nonneg (by linarith [Real.exp_pos a])) ha ?_ hh
  rw [chance,chance,chance,Real.exp_neg,Real.exp_neg,Real.exp_neg,Real.exp_log hp,
    show 2*a = a+a by ring,Real.exp_add]
  field_simp
  ring



end
end Flagship.Containers.Routing
