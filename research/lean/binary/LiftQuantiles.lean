import LiftMeters

/-!
# Adaptive exceptions in a projected cover
-/
namespace Flagship.Binary.Lift
open Finset Filter Function Rate
open scoped Classical Topology
noncomputable section
variable {n m k r h a b d l t s M N K T : ℕ} {p q ε ρ δ α β x y C D R B : ℝ}
variable {W Z : Finset (Fin m → Fin M)} {I J L : Finset (Fin m)} {Y : Alphabet h M}
open Existential Paper
variable {F G : CNF n} {μ : Law n} {a₀ : Fin l → ℕ} {ζ : ℝ} {γ : ℝ → ℝ}
variable {V V' : Piece n b} {full : Bool}
variable {P : Resource} {Q : Cost}
variable {both : Bool} {φ : ℝ → ℝ}

theorem quantile (full both : Bool) (hg : Subpower γ) (hb : 0 ≤ β) (hu : β < 1) :
    Leading (FeasibleAt full (trimmed both β) γ) (1-β) := by
  have he := sub_pos.mpr hu
  apply leading he
  intro α ha
  let a := min (α/3) (1/4)
  let x := (1-a)*(1-β)
  let δ := a*(1-β)/2
  have ha' : 0 < a := by unfold a; positivity
  have ha₁ : a ≤ 1/4 := min_le_right _ _
  have ha₂ : 3*a ≤ α := by linarith [show a ≤ α/3 from min_le_left _ _]
  have hx : 0 < x := mul_pos (by linarith) he
  have hx' : x ≤ 1 := mul_le_one₀ (by linarith) he.le (by linarith)
  have hd : 0 < δ := by unfold δ; positivity
  have hd₁ : δ ≤ a := by unfold δ; nlinarith
  have hd₂ : δ < 1 := by linarith
  have hl : β ≤ (1-δ)*(1-x) := by
    have hr : x + 2*δ = 1-β := by unfold x δ;ring
    nlinarith
  have hlow : (1-α)*(1-β) ≤ (1-δ)*x := by
    have hbase : 1-α ≤ (1-δ)*(1-a) := by nlinarith
    rw [show x = (1-a)*(1-β) from rfl,←mul_assoc]
    exact mul_le_mul_of_nonneg_right hbase he.le
  have hhigh : 1-β+δ ≤ (1+α)*(1-β) := by
    unfold δ
    linarith only [mul_le_mul_of_nonneg_right (by linarith : a/2 ≤ α) he.le]
  filter_upwards [envelope_upper hd,profile hg hx hx' hd hd₂,
    scale_top.eventually_gt_atTop 0,hg.1] with ε hup hlo hs hγ
  have hq := trim_fits both full β
  have hi := bracket (hq.offer hγ (trim_upper (meter_valid both) hb hu hup hs hd))
    (D := (1-δ)*x*scale ε) (by
      intro v hv
      obtain ⟨n,_,F,G,_,hw,E,hE,h⟩ := hq.dominates hlo hv
      have h₁ := (hE.trans (mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg n))).trans_lt hw.2
      obtain ⟨i,hi,hi'⟩ := exists_mem_notMem_of_card_lt_card (Nat.cast_lt.mp h₁)
      exact (high_mem.mp hi).le.trans ((Nat.cast_le.mpr
        ((degree_mono inter_subset_left _).trans (meter_valid both n G i).1)).trans (h i hi')))
  exact ⟨(mul_le_mul_of_nonneg_right hlow hs.le).trans hi.1,
    hi.2.trans (mul_le_mul_of_nonneg_right hhigh hs.le)⟩

end
end Flagship.Binary.Lift
