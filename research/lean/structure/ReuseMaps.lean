import ReuseTail

/-!
# Section estimates and fingerprints on the original variables
-/
namespace Flagship.Containers.Routing.Reused
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V R : Type*} [DecidableEq V] [DecidableEq R]
variable {P Q : Finset V → Prop} {W U X Y Z S E F T I J D : Finset V} {H A G B : Graph V}
variable {q p x y z t a b c d e h w δ : ℝ} {m k n i l r j : ℕ}
variable {L : Finset (V × Fin m) → Prop}
variable {O M K D₀ : Finset (V × Fin m)} {J₀ : Graph (V × Fin m)}

theorem Simple.fix (hh : Simple H L) (hr : ReadTree L O i) (S W : Finset V) :
    Simple (residual H S W) (fun X => L (sheet m S ∪ X)) := by
  intro E he
  obtain ⟨F,hf,rfl⟩ := mem_image.mp he
  obtain ⟨D,hD,hd,hh'⟩ := hh F (mem_filter.mp hf).1
  refine ⟨D \ sheet m S,?_,hd.mono sdiff_subset,?_⟩
  · intro x hx
    obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
    exact mem_product.mpr ⟨mem_sdiff.mpr ⟨(mem_product.mp (hD hx)).1,
      fun ha => hx' (mem_product.mpr ⟨ha,mem_univ _⟩)⟩,mem_univ _⟩
  intro h
  refine hh' (hr.down h ?_)
  intro x hx
  by_cases hu : x ∈ sheet m S
  · exact mem_union_left _ hu
  exact mem_union_right _ (mem_sdiff.mpr ⟨hx,hu⟩)

theorem compare (h : Model H U m r) (hU : S ∪ W ⊆ U) (hs : Legal H S)
    (hq : 0 < q) (ha : 0 ≤ a) :
    ∃ G, Covers G (residual H S W) ∧
      rateCurve r (a/q)*bill q G ≤ loss (odds ((m:ℝ)*a)) (residual H S W) W := by
  obtain ⟨L,O,k,hr,hk,_,hh,hL⟩ := h
  have hS := hL S (subset_union_left.trans hU) hs
  have ht := (hr.sections hS ha hq (sheet m W)).weaken
    (Q:=fun X => L (sheet m S ∪ X)) Subset.rfl (fun _ _ => Iff.rfl) hr.bound hk ha hq.le
  obtain ⟨J,hJ,hj,hc⟩ := ht
  have hb : Based (residual H S W) W := by
    intro E he
    obtain ⟨F,hf,rfl⟩ := mem_image.mp he
    obtain ⟨hF,hu⟩ := mem_filter.mp hf
    exact ⟨sdiff_nonempty.mpr (hs F hF),cut.mpr hu⟩
  have hcard : CardOK (fun X => L (sheet m S ∪ X)) O (sheet m W) ∅ J :=
    ⟨empty_subset _,hJ,fun Y hy _ => hj Y hy⟩
  obtain ⟨G,hg,hg'⟩ := descend hb hq.le (hh.fix hr S W) hcard
  have hg₁ : bill q G ≤ bill q J := by simpa [downstairs] using hg'
  have he : law W ((m:ℝ)*a) (okay (residual H S W)) ≤
      accept (sheet m W) a (fun X => L (sheet m S ∪ X)) := by
    rw [←real_law]
    apply law_mono ha
    intro X hx
    have hw := below.mp hx
    by_cases hi : Legal (residual H S W) (downstairs X)
    · have h₀ := hL _ ((union_subset_union_right hw).trans hU) ((residual_legal hw).mp hi)
      rw [sheets] at h₀
      have h₁ : L (sheet m S ∪ X) :=
        hr.down h₀ (union_subset_union Subset.rfl (below.mpr Subset.rfl))
      simp [okay,hi,testFn,h₁]
    simp only [okay,if_neg hi,testFn]
    split <;> norm_num
  obtain ⟨hp,hlog⟩ := log_okay (fun E h => (hb E h).1)
    (show 0 ≤ (m:ℝ)*a by positivity) W
  have hi := (Real.log_le_iff_le_exp hp).mpr (he.trans hc)
  rw [hlog,neg_le_neg_iff] at hi
  exact ⟨G,hg,(mul_le_mul_of_nonneg_left hg₁ (rate_nn (hr.bound.trans_le hk)
    (by positivity))).trans hi⟩

theorem sections (h : Model H U m r) (hr : 2 ≤ r) (hq : 0 < q) :
    SectionPrice H U (2*(m:ℝ)*Real.log r*q) q (2*m) := by
  intro S W hU _ hs
  have hl := Real.log_pos (show 1 < (r:ℝ) by exact_mod_cast hr)
  obtain ⟨G,hg,hu⟩ := compare h hU hs hq (show 0 ≤ 2*Real.log r*q by positivity)
  rw [mul_div_cancel_right₀ _ hq.ne',show (m:ℝ)*(2*Real.log r*q) =
    2*m*Real.log r*q by ring] at hu
  have h₂ : Real.log r ≤ rateCurve r (2*Real.log r) := by
    refine le_trans ?_ (rate_lower (by omega : 0 < r) (by positivity))
    linarith
  refine ⟨G,hg,?_⟩
  calc
    _ = 2*(m:ℝ)*q*(Real.log r*bill q G) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right h₂ (bill_pos hq.le G)).trans hu) (by positivity)

theorem maps (h : Model H U m r) (hm : 1 ≤ m) (hr : 2 ≤ r)
    (hq : 0 < q) (hd : 0 < δ) (hd' : δ ≤ 2) :
    Maps H U q δ (4*(m:ℝ)^2*Real.log r) := by
  have hl := Real.log_pos (show 1 < (r:ℝ) by exact_mod_cast hr)
  have hb : δ ≤ 2*(m:ℝ) := by linarith [show 1 ≤ (m:ℝ) by exact_mod_cast hm]
  rw [show 4*(m:ℝ)^2*Real.log r = 2*(m:ℝ)*(2*m*Real.log r) by ring]
  exact section_maps (by positivity) hb hq hd (fun _ => sections h hr hq)

end
end Flagship.Containers.Routing.Reused
