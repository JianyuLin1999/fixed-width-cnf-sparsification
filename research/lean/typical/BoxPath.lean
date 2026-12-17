import BoxEntropy

/-!
# A finite partition giving the exact entropy coefficient up to arbitrary slack
-/
namespace Typical.Boxes
open Finset Filter Function
open scoped Classical Topology
noncomputable section
variable {I J K U V W X Y Z A B C D : Type} {k n s m b r u v d h l : ℕ}
variable {p q a c x y z t L M N H R δ ε η γ β θ : ℝ}
open Real Color
variable [Fintype J] [DecidableEq J] [Fintype U] [Fintype V]


variable {t z : State}

theorem step_size (z : State) (k : ℕ) (he : 0 < ε) :
    ∃ η c : ℝ, 0 < η ∧ 0 < c ∧
    ∀ t : State, t.a = z.a → z.p ≤ t.p → Trade k t η c (t.rate + ε) := by
  let C := log (1/z.p)
  have hC : 0 < C := z.lpos.trans_le (z.at_most z le_rfl)
  have hz := z.white_pos
  obtain ⟨η,hη,h⟩ := exists_between (show (0:ℝ) <
      min (z.a/2) (z.a*ε/(3*C+2*ε)) from lt_min (by positivity) (by positivity))
  rw [lt_min_iff,lt_div_iff₀ (by positivity),lt_div_iff₀ (by positivity)] at h
  let K := exp C * exp 1 ^ k + k * exp 1
  have hK : 0 < K := by unfold K; positivity
  obtain ⟨c,hc,hc'⟩ := exists_between (show (0:ℝ) < min 1 (η/2/K) by positivity)
  rw [lt_min_iff,lt_div_iff₀ hK] at hc'
  refine ⟨η,c,hη,hc,fun t ha hp => ?_⟩
  have ht : t.rate ≤ C := t.at_most z hp
  have hv : z.a < t.θ := ha.symm.trans_lt (lt_add_of_pos_left _ t.red_pos)
  refine ⟨hη,by linarith [h.1],hc,hc'.1.le,?_,?_⟩
  · exact (mul_le_mul_of_nonneg_left
      (add_le_add_left (mul_le_mul_of_nonneg_right (exp_le_exp.mpr ht) (by positivity))
        ((k:ℝ)*exp 1)) hc.le).trans hc'.2.le
  nlinarith [h.2,mul_le_mul_of_nonneg_left ht hη.le]

theorem follow (hk : 1 ≤ Fintype.card J) (z : State)
    (ht : 0 < η) (hc : 0 < c)
    (hf : ∀ v : State, v.a = z.a → z.p ≤ v.p → Trade (Fintype.card J) v η c (v.rate+ε))
    (n : ℕ) (t : State) (ha : t.a = z.a) (hp : z.p < t.p)
    (hs : t.p-z.p ≤ ((n:ℝ)+1)*(η*c/2)) :
    Achievable J t z (t.potential-z.potential+(t.p-z.p)*ε) := by
  have small (t u : State) (hv : t.a = z.a) (hu : u.a = t.a) (hh : z.p ≤ u.p)
      (hl : u.p < t.p) (hg : t.p-u.p ≤ η*c/2) :
      Achievable J t u (t.potential-u.potential+(t.p-u.p)*ε) := by
    refine (step hk (hf t hv (hh.trans hl.le)) hu hl hg).more ?_
    linarith [t.tangent hu]
  induction n generalizing t with
  | zero =>
    exact small t z ha ha.symm le_rfl hp (by simpa using hs)
  | succ n ih =>
    by_cases h : t.p-z.p ≤ η*c/2
    · exact small t z ha ha.symm le_rfl hp h
    have hv : 0 < η*c/2 := by positivity
    let u : State := ⟨t.p-η*c/2,t.a,by linarith [z.red_pos],t.white_pos,by linarith [t.total]⟩
    have heq : u.p = t.p-η*c/2 := rfl
    have h₁ : z.p < u.p := by linarith
    have h₂ : u.p < t.p := by linarith
    have h₃ : u.p-z.p ≤ ((n:ℝ)+1)*(η*c/2) := by
      rw [Nat.cast_succ] at hs
      linarith
    exact ((small t u ha rfl h₁.le h₂ (by linarith)).plus
      (ih u ha h₁ h₃)).more (by linarith)

theorem path (hk : 1 ≤ Fintype.card J) (ha : t.a = z.a) (hp : z.p < t.p)
    (he : 0 < ε) : Achievable J t z (t.potential-z.potential+(t.p-z.p)*ε) := by
  obtain ⟨η,c,hη,hc,hf⟩ := step_size z (Fintype.card J) he
  obtain ⟨n,hn⟩ := exists_nat_gt ((t.p-z.p)/(η*c/2))
  rw [div_lt_iff₀ (by positivity)] at hn
  exact follow hk z hη hc hf n t ha hp (by nlinarith)

end
end Typical.Boxes
