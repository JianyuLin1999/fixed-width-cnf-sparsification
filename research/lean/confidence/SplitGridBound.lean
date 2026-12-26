import SplitGridStep

/-!
# A whole interval for families with gaps in their subset sums
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {W U S D B : Finset V}
variable {w : V → ℝ} {t s x T : ℝ}
variable {k m n : ℕ}
variable {f : I → Finset V} {P Q J : Finset I} {i j : I}

theorem Family.grid_separated (h : Family W w f T) (g : GridGap w s)
    (J : Finset I) (hs : Separated w f J) :
    (∀ m : ℕ, left W w f T J ≤ m+1 → (J.card:ℝ) ≤ (2:ℝ)^m * (3/2)) ∧
    (∀ m : ℕ, left W w f T J ≤ m+s → (J.card:ℝ) ≤ (2:ℝ)^m) := by
  induction J using Finset.strongInductionOn with
  | _ J ih =>
    have tight : IntegerPrior W w f T J :=
      fun R hr => (ih R hr (hs.sub hr.1)).1
    have prior : Prior W w f T J s 1 := by
      intro R hr _ m hl
      rw [mul_one]
      exact (ih _ hr (hs.sub hr.1)).2 _ hl
    refine ⟨fun _ hu => h.grid_cut g hs prior tight hu,?_⟩
    intro m hu
    by_cases hc : 1 < J.card
    case neg =>
      have he : (J.card:ℝ) ≤ 1 := by exact_mod_cast le_of_not_gt hc
      exact he.trans (one_le_pow₀ (by norm_num))
    obtain ⟨P,Q,p,hy⟩ := h.oriented hc
    rcases g.cases _ (h.gain p.first) with hx|⟨hx,hx'⟩|hx
    · exact h.grid_small g p prior hx hu
    · exact h.grid_middle p hy tight hx hx' hu
    exact h.grid_large g p hy prior hx hu

theorem Family.grid (h : Family W w f T) (g : GridGap w s) (J : Finset I)
    (hu : left W w f T J ≤ m+s) : (J.card:ℝ) ≤ (2:ℝ)^m := by
  induction J using Finset.strongInductionOn generalizing m with
  | _ J ih =>
    by_cases hs : Separated w f J
    · exact (h.grid_separated g J hs).2 m hu
    unfold Separated at hs
    push Not at hs
    obtain ⟨i,hi,j,hj,hn,hl⟩ := hs
    obtain ⟨P,Q,hp,hq,h₁,_,he,ha,hb⟩ := h.unit_split hi hj hn hl
    cases m with
    | zero =>
      norm_num at hu
      linarith [h.remaining h₁,g.upper]
    | succ m =>
      push_cast at hu
      have hpa := ih _ hp (m:=m) (by linarith)
      have hqb := ih _ hq (m:=m) (by linarith)
      rw [he,Nat.cast_add,pow_succ]
      linarith

theorem Family.grid_card (h : Family W w f T) (g : GridGap w s)
    (hu : T ≤ m+s) (J : Finset I) : J.card ≤ 2^m := by
  have hd : left W w f T J ≤ T := sub_le_self _ (sum_nonneg fun v _ => h.pos v)
  exact_mod_cast h.grid g J (m:=m) (hd.trans hu)

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
