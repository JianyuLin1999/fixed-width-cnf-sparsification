import IntegerConverse
import GraphLower

/-!
# The cost just below the critical scale
-/
namespace Typical.Links
open Finset Extensions Signal Induced Trials Blocks Packing Profile Filter Moments
open scoped Classical Topology
noncomputable section
variable {n i s h m K t j : ℕ} {H R : Graph n 2} {A F : Finset (Point n)} {X B : Point n}
variable {x y z u d a b γ C D T : ℝ}
open Trim Face Escape
variable {δ ξ ε α : ℝ} {M N : ℕ} {W : Dictionary n}
variable {err : ℕ → ℝ} {pieces : ℕ → ℕ}

theorem edge_slack (hα : α < ((m+1+1:ℕ):ℝ)*Real.log 2)
    (hb : 1 < b) (he : 0 < ε) :
    ∃ γ a, 1 < γ ∧ γ < b ∧ α < a ∧ a < ((m+1+1:ℕ):ℝ)*Real.log 2 ∧
      coefficient m α b-ε/4 < coefficient m a γ := by
  have hb' : b ≠ 0 := by linarith
  let d := coefficient m α b-ε/4
  have hd : d < coefficient m α b := sub_lt_self _ (by positivity)
  have hc : ContinuousAt (coefficient m α) b := by
    unfold coefficient charge
    fun_prop (disch:=assumption)
  have hlt : ∀ᶠ γ in 𝓝[<] b, γ < b := self_mem_nhdsWithin
  obtain ⟨γ,hg,hg₁,hg₂⟩ := (hlt.and (((eventually_gt_nhds hb).filter_mono nhdsWithin_le_nhds).and
    ((hc.tendsto.mono_left nhdsWithin_le_nhds).eventually_const_lt hd))).exists
  have h₀ : Continuous (fun u => coefficient m u γ) := by unfold coefficient charge; fun_prop
  have h₁ : ∀ᶠ u in 𝓝[>] α, α < u := self_mem_nhdsWithin
  obtain ⟨a,ha,ha',h⟩ := (h₁.and (((eventually_lt_nhds hα).filter_mono nhdsWithin_le_nhds).and
    ((h₀.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually_const_lt hg₂))).exists
  exact ⟨γ,a,hg₁,hg,ha,ha',h⟩


def previous (m : ℕ) (b : ℝ) := ratio m ^ 2 * FirstWindow.cap b

theorem previous_eq (m : ℕ) (b : ℝ) :
    previous m b = coefficient m (((m+1:ℕ):ℝ)*Real.log 2) b := by
  induction m with
  | zero =>
    unfold previous FirstWindow.cap FirstWindow.mask ratio coefficient charge
    push_cast
    rw [pow_zero,div_one,one_pow,one_mul,pow_two,← Real.exp_add]
    congr 1
    ring
  | succ m ih =>
    have hp : 4 * previous (m+1) b = previous m b := by
      unfold previous ratio
      rw [pow_succ]
      ring_nf
    apply mul_left_cancel₀ (by norm_num : (4:ℝ) ≠ 0)
    rw [hp,ih,coefficient_shift]
    push_cast
    congr 2
    ring

theorem left_barrier (m : ℕ) (hb : 1 < b) (hb' : b ≤ 2)
    (hs : AtMost 2 b err) (he : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ Below m err (previous m b) ε c := by
  have h : ((m+1:ℕ):ℝ)*Real.log 2 < ((m+1+1:ℕ):ℝ)*Real.log 2 :=
    mul_lt_mul_of_pos_right (by simp) log2_pos
  obtain ⟨γ,a,hg,hg',ha,ha',hc⟩ := edge_slack (m:=m) h hb he
  rw [previous_eq]
  exact integer_converse hg (hg'.trans_le hb') hg' ha ha' he
    (coefficient_le m (mul_nonneg (Nat.cast_nonneg _) log2_pos.le) hb.le) hc hs

theorem left_lower (hb : 1 < b) (hb' : b ≤ 2) (hs : AtMost 2 b err)
    (ht : Tendsto (fun n => Buckets.norm m n (pieces n)) atTop (𝓝 0)) :
    Lower 2 pieces err (previous m b) := by
  intro ε he
  obtain ⟨c,hc,h⟩ := left_barrier m hb hb' hs he
  exact h pieces (ht.eventually_le_const hc)

theorem left_law (hb : 1 < b) (hb' : b ≤ 2) (hs : AtMost 2 b err)
    (hd : ∀ᶠ n in atTop, 0 ≤ err n) (hs' : b = 2 ∨ AtLeast 2 b err)
    (hM : ∀ᶠ n in atTop, 0 < pieces n)
    (rate : Tendsto (fun n => Real.log (pieces n) / scale 2 n) atTop
        (𝓝 (((m+1:ℕ):ℝ)*Real.log 2)))
    (ht : Tendsto (fun n => Buckets.norm m n (pieces n)) atTop (𝓝 0)) :
    Sharp 2 pieces err (previous m b) := by
  refine ⟨left_lower hb hb' hs ht,?_⟩
  rw [previous_eq]
  apply Tables.upper (mul_lt_mul_of_pos_right (by simp) log2_pos) hb.le hM _ rate
  intro γ hg
  rw [← boundary_two] at hs'
  exact tail_ok (le_refl 2) hb.le hg hd hs'

end
end Typical.Links
