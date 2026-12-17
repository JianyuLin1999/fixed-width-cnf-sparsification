import DensityBlock
import Transfer

/-!
# The uniform weighted prefix bound

Only the first block is extracted at each induction step. The remaining
family is again an extension family in the same host.
-/
namespace Typical.Extensions
open Finset Blocks Signal Face
open scoped Classical
noncomputable section
variable {n k p Q t : ℕ} {H : Graph n k} {X : Point n} {h a σ s b : ℝ}

theorem Control.prefix_bound (c : Control H p Q h a σ) (D : Graph n k)
    (hp : Payment k p h σ s b) (hq : X.card+p*t+p ≤ Q) :
    ((p*t).factorial:ℝ) * (∑ U ∈ grows H X (p*t), weight D b t U) ≤
      volume n k X.card (p*t) * level H (layer p D) p Q a s X ^ t := by
  induction t generalizing X with
  | zero => simp [weight]
  | succ t ih =>
    have hj : k ≤ p*t ∨ t = 0 := by
      by_cases ht : t = 0
      · exact Or.inr ht
      exact Or.inl (c.width.trans (Nat.le_mul_of_pos_right p (Nat.pos_of_ne_zero ht)))
    have h₁ := block_step D b c.width hj
      (fun _ hU => (mem_grows.mp hU).1) (grows_split H X p (p*t))
    have h₂ := c.weighted (X:=X) (t:=t) D hp (by omega)
    rw [Nat.mul_succ,Nat.add_comm (p*t) p,volume_add]
    apply h₁.trans
    let f := fun U => weight D b 1 U * level H (layer p D) p Q a s (X ∪ U)^t
    have hrow (U) (hU : U ∈ grows H X p) :
        weight D b 1 U *
        (((p*t).factorial:ℝ) * ∑ T ∈ grows H (X ∪ U) (p*t), weight D b t T) ≤
        volume n k (X.card+p) (p*t) * f U := by
      obtain ⟨hc,hd,_⟩ := mem_grows.mp hU
      have he := card_union_of_disjoint hd
      rw [hc] at he
      have hh := ih (X:=X ∪ U) (by rw [Nat.mul_succ] at hq; omega)
      rw [he] at hh
      refine (mul_le_mul_of_nonneg_left hh (weight_pos _ _ _ _).le).trans_eq ?_
      unfold f
      ring
    apply le_trans (mul_le_mul_of_nonneg_left (sum_le_sum hrow) (fact_pos _).le)
    rw [← mul_sum]
    apply le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h₂ (volume_pos c.size _ _ _).le) (fact_pos _).le)
    rw [ideal]
    have hf := fact_pos p
    exact le_of_eq (by field_simp)

theorem Control.root_bound (c : Control H p Q h a σ) (D : Graph n k)
    (hp : Payment k p h σ s b) (hq : p*t+p ≤ Q) :
    ((p*t).factorial:ℝ) * (∑ U ∈ layer (p*t) H, weight D b t U) ≤
      volume n k 0 (p*t) * level H (layer p D) p Q a s ∅ ^ t := by
  simpa only [grows_empty c.hk,card_empty] using
    c.prefix_bound (X:=∅) (t:=t) D hp (by simpa using hq)

theorem thin_root {C : ℝ} {D : Graph n k} (H : Graph n k) (hk : 0 < k) (hn : 0 < n)
    (h : ¬ thick p C D) :
    freq H (layer p D) p ∅ ≤ price C p := by
  have he : ((layer p D ∩ grows H ∅ p).card:ℝ) ≤ (layer p D).card :=
    Nat.cast_le.mpr (card_le_card inter_subset_left)
  rw [freq,card_empty]
  apply le_trans (div_le_div_of_nonneg_right he (ideal_pos hn _ _ _).le)
  rw [ideal,volume_root hk]
  have hs := lt_of_not_ge h
  have hf := fact_pos p
  field_simp
  linarith

def nearLayer (H D : Graph n k) (j L : ℕ) := close (edges n k) D L (layer j H)

theorem mem_nearLayer {D : Graph n k} {j L : ℕ} :
    X ∈ nearLayer H D j L ↔ X ∈ layer j H ∧ misses (edges n k) D X ≤ L :=
  mem_filter

theorem mass_from_weight {D : Graph n k} {j L : ℕ} {K : ℝ}
    (hw : ∀ U ∈ nearLayer H D j L, Real.exp (-K) ≤ weight D b t U) :
    Real.exp (-K) * (nearLayer H D j L).card ≤ ∑ U ∈ layer j H, weight D b t U := by
  rw [mul_comm,← nsmul_eq_mul,← sum_const]
  exact (sum_le_sum hw).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun _ _ _ => (weight_pos _ _ _ _).le))

def surcharge (k : ℕ) (b rate₀ β : ℝ) := b*rate₀/β * ((2:ℝ)^k*k.factorial)

theorem weight_lower {D : Graph n k} {L : ℕ} {rate₀ β r : ℝ}
    (hk : 2 ≤ k) (hp : k ≤ p) (hb : 0 ≤ b) (hl : 0 ≤ rate₀) (hβ : 0 < β)
    (ht : 2*k ≤ p*t) (ht' : β*r ≤ ((p*t:ℕ):ℝ)) (hL : (L:ℝ) ≤ rate₀*r)
    (hU : X ∈ nearLayer H D (p*t) L) :
    Real.exp (-surcharge k b rate₀ β) ≤ weight D b t X := by
  obtain ⟨hx,hm⟩ := mem_nearLayer.mp hU
  have hc := (mem_filter.mp hx).2
  have hv : (0:ℝ) < (p*t).choose k := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hs : missing D X ≤ rate₀*r := (Nat.cast_le.mpr hm).trans hL
  have hu : (t:ℝ) ≤ ((p*t:ℕ):ℝ) := Nat.cast_le.mpr (Nat.le_mul_of_pos_left _ (by omega))
  have hj : (1:ℝ) ≤ ((p*t:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ p*t by omega)
  have he : ((p*t:ℕ):ℝ)^2 ≤ (2:ℝ)^k*k.factorial * (p*t).choose k :=
    (pow_le_pow_right₀ hj hk).trans (power_choose ht)
  rw [weight,density,hc,Real.exp_le_exp,neg_mul,neg_le_neg_iff,← mul_div_assoc,
    div_le_iff₀ hv]
  calc
    _ ≤ b*((p*t:ℕ):ℝ) * (rate₀*(((p*t:ℕ):ℝ)/β)) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hu hb)
        (hs.trans (mul_le_mul_of_nonneg_left ((le_div_iff₀ hβ).mpr (by linarith)) hl))
        (by unfold missing; positivity) (by positivity)
    _ = b*rate₀/β * ((p*t:ℕ):ℝ)^2 := by ring
    _ ≤ _ := by
      unfold surcharge
      rw [mul_assoc (b*rate₀/β) _ ((Nat.choose _ _):ℝ)]
      exact mul_le_mul_of_nonneg_left he (by positivity)

/-- A deterministic certificate. The hypothesis about the root depends
only on the number of small cliques in D. -/
theorem Control.near_bound (c : Control H p Q h a σ) {D : Graph n k}
    {L : ℕ} {K A C C' r : ℝ}
    (hp : Payment k p h σ s b) (hq : p*t+p ≤ Q)
    (hw : ∀ U ∈ nearLayer H D (p*t) L, Real.exp (-K) ≤ weight D b t U)
    (hs : price C p + s + Q*a ≤ price C' p)
    (ht : A*r+K ≤ C'*(p*t:ℝ))
    (hd : ¬ thick p C D) :
    ((p*t).factorial:ℝ) * (nearLayer H D (p*t) L).card ≤
      price A r * volume n k 0 (p*t) := by
  have he : level H (layer p D) p Q a s ∅ ≤ price C' p := by
    rw [level,card_empty,Nat.cast_zero,sub_zero]
    linarith [thin_root H c.hk c.size hd]
  have hz := level_nonneg H (layer p D) p c.alpha.le hp.offset.le
    (show (∅:Point n).card ≤ Q by simp)
  have ht' : level H (layer p D) p Q a s ∅ ^ t ≤ Real.exp (-K)*price A r := by
    apply (pow_le_pow_left₀ hz he _).trans
    rw [price,price,← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp]
    linarith
  apply le_of_mul_le_mul_left _ (Real.exp_pos (-K))
  rw [mul_left_comm (Real.exp (-K)) ((p*t).factorial:ℝ)]
  refine (mul_le_mul_of_nonneg_left (mass_from_weight hw) (fact_pos _).le).trans
    ((c.root_bound D hp hq).trans ?_)
  exact (mul_le_mul_of_nonneg_left ht' (volume_pos c.size _ _ _).le).trans_eq (by ring)

end
end Typical.Extensions
