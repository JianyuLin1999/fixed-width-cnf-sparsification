import ConfidenceBudget

/-!
# Exposing arrivals in two intervals
-/
namespace Flagship.Containers.Routing.Precision
open Finset Function Fragments Profile Pivotal
open scoped Classical
noncomputable section
variable {V I J : Type*} [DecidableEq V] [DecidableEq I] [DecidableEq J]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v : V}
variable {w : V → ℝ} {f g : Finset V → ℝ} {a b c t u q p x y z δ L r₀ T : ℝ}
variable {i j k d m n l h r : ℕ} {π : V → I} {P : I → V → Prop}
variable {s M B₀ C ε α β : ℝ} {w' : V → ℝ} {P : Graph V → Prop}

theorem compose (W : Finset V) (w : V → ℝ) (a b : ℝ) (f : Finset V → ℝ) :
    mean W w (a+b) f =
      mean W w a (fun X => mean W w b (fun Y => f (X ∪ Y))) := by
  induction W using Finset.induction_on generalizing f with
  | empty => simp [mean,Profile.line]
  | @insert v W hv ih =>
    simp only [insert_mean hv,insert_union,union_insert,insert_idem]
    rw [Profile.linear,Profile.linear,ih,ih,add_mul,neg_add,Real.exp_add]
    ring

theorem live_legal (h : Legal H (X ∪ Y)) : Legal (live H X) Y := by
  intro F hf he
  obtain ⟨E,hE,rfl⟩ := (lives hf).1
  exact h E hE (fun v hv => by
    by_cases hv' : v ∈ X
    · exact mem_union_left _ hv'
    exact mem_union_right _ (he (mem_sdiff.mpr ⟨hv,hv'⟩)))

theorem live_rank (hr : ranked H W k) (X : Finset V) : ranked (live H X) W k := by
  intro F hf
  obtain ⟨⟨E,he,rfl⟩,hn⟩ := lives hf
  exact ⟨hn,sdiff_subset.trans (hr _ he).2.1,(card_le_card sdiff_subset).trans (hr _ he).2.2⟩

theorem live_price (hc : Costly H w T) (hl : Legal H X) : Costly (live H X) w T := by
  intro A ha
  refine hc A ⟨?_,ha.2⟩
  intro E he
  obtain ⟨F,hf,hfe⟩ := (residual_cover hl).1 E he
  obtain ⟨G,hg,hgf⟩ := ha.1 F hf
  exact ⟨G,hg,hgf.trans hfe⟩

theorem absent (hl : ¬Legal H X) (W : Finset V) (w : V → ℝ) (t : ℝ) :
    mean W w t (fun Y => okay H (X ∪ Y)) = 0 := by
  rw [← Profile.fixed W w t 0]
  apply Profile.same _ w t
  intro Y _
  exact if_neg (fun h : Legal H (X ∪ Y) => hl fun E he hs => h E he (hs.trans subset_union_left))

end
end Flagship.Containers.Routing.Precision
