import OccurrenceExceptions
import PrintedCosts

/-!
# Exact optimal occurrence quantiles with adaptive exceptions
-/
namespace Flagship.Binary.Paper
open Finset Filter Function Rate
open scoped Classical Topology
noncomputable section
variable {n m k r h a b d l u t s M N K T : ℕ} {p q ε ρ δ α β x y C D R : ℝ}
variable {F G : CNF n} {S U : Set (Assignment n)} {i j : Fin n} {b₁ b₂ : Bool} {c : Clause n}


variable {f : Meter}

theorem trim_upper (hf : Admissible f) (hb : 0 ≤ β) (hu : β < 1)
    (hr : Upper ε δ) (hs : 0 < scale ε) (hd : 0 < δ) :
    Possible (Trim f β) ε ((1-β+δ)*scale ε) := by
  have he := sub_pos.mpr hu
  apply from_partition (by positivity)
  filter_upwards [hr] with n hn
  intro F hw
  obtain ⟨M,G,hM,hG,_,h⟩ := hn F hw
  refine ⟨M,G,hM,hG,?_⟩
  intro i
  obtain ⟨hv,θ,_,_,U,hm,ha,hb'⟩ := h i
  refine ⟨hv,?_⟩
  by_cases hθ : θ ≤ 1-β
  · refine ⟨∅,by simp; positivity,fun v _ => (Nat.cast_le.mpr (hf n (G i) v).2).trans ?_⟩
    exact (ha v).trans (by linarith only [mul_le_mul_of_nonneg_right hθ hs.le])
  refine ⟨U,hm.trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)),?_⟩
  intro v hvs
  exact (Nat.cast_le.mpr (hf n (G i) v).2).trans
    ((hb' v hvs).trans (mul_le_mul_of_nonneg_right (by linarith) hs.le))

theorem quantile (hf : Admissible f) (hb : 0 ≤ β) (hu : β < 1) :
    Leading (Possible (Trim f β)) (1-β) := by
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
  filter_upwards [envelope_upper hd,envelope_lower hx hx' hd hd₂,
    scale_top.eventually_gt_atTop 0] with ε hup hlo hs
  have hi := bracket (trim_upper hf hb hu hup hs hd)
    (fun _ h => (trim_lower hf hlo hl h).le)
  exact ⟨(mul_le_mul_of_nonneg_right hlow hs.le).trans hi.1,
    hi.2.trans (mul_le_mul_of_nonneg_right hhigh hs.le)⟩

theorem both_quantiles (hb : 0 ≤ β) (hu : β < 1) :
    Leading (Possible (Trim sumSigns β)) (1-β) ∧ Leading (Possible (Trim largerSign β)) (1-β) :=
  ⟨quantile total_valid hb hu,quantile max_valid hb hu⟩

end
end Flagship.Binary.Paper
