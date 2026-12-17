import PivotalMoment

/-!
# Linear coefficient and the logarithmic derivative
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}


namespace Pivotal
open Shadow
variable {X Z D : Finset V} {c w : ℝ} {f : Finset V → ℝ}

theorem open_one : opens H X {v} ↔ Legal H X ∧ ¬ Legal H (insert v X) := by
  constructor
  · rintro ⟨hx,hf⟩
    obtain ⟨E,he,hs⟩ := (lives hf).1
    exact ⟨hx,fun hy => hy _ he (by simpa using (cut (S:=X) (W:={v})).mp hs.subset)⟩
  rintro ⟨hx,ht⟩
  unfold Legal at ht
  push Not at ht
  obtain ⟨E,he,hs⟩ := ht
  have hh (A : Finset V) (ha : A.Nonempty) (h : A ⊆ {v}) : A = {v} := by
    obtain ⟨x,hx⟩ := ha
    have h₁ := mem_singleton.mp (h hx)
    subst x
    exact Subset.antisymm h (singleton_subset_iff.mpr hx)
  have hE := hh (E \ X) (sdiff_nonempty.mpr (hx _ he)) (cut.mpr (by simpa using hs))
  exact ⟨hx,mem_filter.mpr ⟨is_tail.mpr ⟨⟨E,he,hE⟩,singleton_nonempty _⟩,
    fun A ha => hh A (is_tail.mp ha).2⟩⟩

theorem core_one (hb : Based H W) (a : ℝ) (v : V) :
    law W a (fun Z => bit (v ∈ core H Z)) = odds a * law W a (stops H v) := by
  rw [←law_scale,law,law,op,op]
  have he := swap hb (odds a) {v} 1
  simp only [card_singleton,pow_one,mul_one,pointed,singleton_nonempty,true_and,
    singleton_subset_iff,open_one] at he
  simp only [stops,bit,mul_ite,mul_one,mul_zero]
  exact congrArg (fun u => u/(Real.exp a)^W.card) he.symm

theorem core_total (hb : Based H W) (ha : 0 < a) :
    law W a (fun Z => ((core H Z).card : ℝ)) =
      odds a * (accept W a (Legal H) * instant H W a) := by
  have h (Z : Finset V) (hs : Z ⊆ W) :
      ((core H Z).card : ℝ) = ∑ v ∈ W, bit (v ∈ core H Z) := by
    have hm : W.filter (fun v => v ∈ core H Z) = core H Z := by
      ext v
      rw [mem_filter]
      exact and_iff_right_of_imp fun h => hs (mem_filter.mp h).1
    refine ((sum_boole (R:=ℝ) (fun v => v ∈ core H Z) W).trans (by rw [hm])).symm.trans ?_
    refine sum_congr rfl fun v _ => ?_
    by_cases h : v ∈ core H Z <;> simp [bit,h]
  rw [law_congr h a,law_sum W (fun v Z => bit (v ∈ core H Z)),← instant_eq hb ha,
    mul_sum]
  exact sum_congr rfl fun v _ => core_one hb a v

end Pivotal

end
end Flagship.Containers.Routing
