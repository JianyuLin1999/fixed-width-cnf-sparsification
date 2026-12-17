import DensityStep

/-!
# From legal vertices to a weighted block
-/
namespace Typical.Extensions
open Finset Induced Blocks
open scoped Classical
noncomputable section
variable {n k p Q t d : ℕ} {H : Graph n k} {X : Point n} {h a σ s B b : ℝ}

theorem Control.iterate (c : Control H p Q h a σ) (F : Finset (Point n))
    (hs : 0 ≤ s) (hb : 0 ≤ B) (hq : X.card+d+p*(t+1) ≤ Q) :
    (∑ U ∈ grows H X d, floorPower H F p Q t a s B (X ∪ U)) ≤
    (1+2*σ)^d * ideal n k X.card d * floorPower H F p Q t a s B X := by
  have hσ := c.pos
  induction d generalizing X with
  | zero => simp
  | succ d ih =>
    have hp : p ≤ p*(t+1) := Nat.le_mul_of_pos_right _ (by omega)
    have hj (v : Fin n) (hv : v ∈ nexts H X) :
        (∑ U ∈ grows H (insert v X) d, floorPower H F p Q t a s B (insert v X ∪ U)) ≤
        (1+2*σ)^d * ideal n k (X.card+1) d * floorPower H F p Q t a s B (insert v X) := by
      have hi := card_insert_of_notMem (mem_nexts.mp hv).1
      simpa only [hi] using ih (X:=insert v X) (by omega)
    have hstep := c.step F hs hb (X:=X) (t:=t) (by omega) (by omega)
    have he := sum_first H X X d (fun W => floorPower H F p Q t a s B (X ∪ W))
    simp only [joint_self,both_self,union_insert,← insert_union] at he
    apply le_of_mul_le_mul_left _ (show 0 < (d:ℝ)+1 by positivity)
    rw [he]
    refine (sum_le_sum hj).trans ?_
    rw [← mul_sum]
    refine le_trans (mul_le_mul_of_nonneg_left hstep
      (mul_nonneg (by positivity) (ideal_pos c.size _ _ _).le)) ?_
    rw [pow_succ _ d,← mul_assoc ((d:ℝ)+1),mul_left_comm ((d:ℝ)+1) _ (ideal _ _ _ _),
      ideal_step c.hk]
    exact le_of_eq (by ring)

theorem weighted_max {I : Type*} (T F : Finset I) [DecidableEq I]
    (w f : I → ℝ) (hw : ∀ U ∈ T, w U ≤ 1) (hw' : ∀ U ∈ T, 0 ≤ w U)
    {u z : ℝ} (hz : 0 ≤ z) (hsmall : ∀ U ∈ T, U ∉ F → w U ≤ z)
    (hu : 0 ≤ u) :
    (∑ U ∈ T, w U*f U) + T.card*u ≤
      ((F ∩ T).card + T.card*z)*u + ∑ U ∈ T, max u (f U) := by
  have hsum : (∑ U ∈ T, w U) ≤ (F ∩ T).card + T.card*z := by
    have hw₀ (U) (hU : U ∈ T) : w U ≤ (if U ∈ F then (1:ℝ) else 0)+z := by
      by_cases hm : U ∈ F
      · rw [if_pos hm]
        exact (hw U hU).trans (le_add_of_nonneg_right hz)
      rw [if_neg hm,zero_add]
      exact hsmall U hU hm
    refine (sum_le_sum hw₀).trans_eq ?_
    rw [sum_add_distrib,sum_ite_mem,inter_comm T F,sum_const,sum_const,
      nsmul_eq_mul,nsmul_eq_mul,mul_one]
  have hrow (U) (hU : U ∈ T) : w U*f U+u ≤ w U*u + max u (f U) := by
    have h₁ := mul_le_mul_of_nonneg_left (le_max_right u (f U)) (hw' U hU)
    have h₂ := mul_le_mul_of_nonneg_left (le_max_left u (f U)) (sub_nonneg.mpr (hw U hU))
    linarith
  have hh := sum_le_sum hrow
  rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,← sum_mul] at hh
  exact hh.trans (add_le_add_left (mul_le_mul_of_nonneg_right hsum hu) _)

structure Payment (k p : ℕ) (h σ s b : ℝ) : Prop where
  offset : 0 < s
  weight : 0 ≤ b
  cheap : Real.exp (-(b / p.choose k)) ≤ s/8
  drift : (1+2*σ)^p ≤ 1+s/4
  tiny : 3^p*h ≤ s/4

private theorem pay {M N w y x g u : ℝ}
    (h₁ : w+N*u ≤ (x+N*(s/8))*u + y)
    (h₂ : y ≤ (1+2*σ)^p*M*u)
    (h₃ : Trials.Around (3^p*h) M N)
    (h₄ : x/M+s ≤ g) (hm : 0 < M) (hu : 0 ≤ u)
    (h₅ : 3^p*h ≤ 1) (hp : Payment k p h σ s b) :
    w ≤ M*(u*g) := by
  have hz := hp.offset
  have hn : N ≤ 2*M := by linarith [h₃.2,mul_le_mul_of_nonneg_right h₅ hm.le]
  have hl : M - s/4*M ≤ N := by linarith [h₃.1,mul_le_mul_of_nonneg_right hp.tiny hm.le]
  have hx : x + s*M ≤ g*M := by
    have := mul_le_mul_of_nonneg_right h₄ hm.le
    rwa [add_mul,div_mul_cancel₀ _ hm.ne'] at this
  have hy := mul_le_mul_of_nonneg_right hp.drift hm.le
  have hc : (x+N*(s/8)) + (1+2*σ)^p*M - N ≤ M*g := by
    linarith [mul_le_mul_of_nonneg_right hn hz.le,mul_pos hz hm]
  linarith [mul_le_mul_of_nonneg_right hc hu]

theorem Control.weighted (c : Control H p Q h a σ) (D : Graph n k)
    (hp : Payment k p h σ s b) (hq : X.card+p+p*(t+1) ≤ Q) :
    (∑ U ∈ grows H X p, weight D b 1 U * level H (layer p D) p Q a s (X ∪ U)^t) ≤
      ideal n k X.card p * level H (layer p D) p Q a s X^(t+1) := by
  let T := grows H X p
  let F := layer p D
  let u := level H F p Q a s X ^ t
  let f := fun U => level H F p Q a s (X ∪ U)^t
  have hs := hp.offset.le
  have hu : 0 ≤ u := pow_nonneg (level_nonneg H F p c.alpha.le hs (by omega)) _
  have hw (U) (hu : U ∈ T) (hU : U ∉ F) : weight D b 1 U ≤ s/8 :=
    (weight_small D hp.weight _ (mem_grows.mp hu).1 c.width hU).trans hp.cheap
  have ha := weighted_max T F (weight D b 1) f
    (fun U _ => weight_le_one D hp.weight _ _) (fun _ _ => (weight_pos _ _ _ _).le)
    (by positivity : 0 ≤ s/8) hw hu
  have hb := c.iterate (d:=p) (t:=t) F hs hu hq
  rw [floorPower,max_self] at hb
  have hc := c.rows.growth c.hk c.size c.nonneg c.one (X:=X) (p:=p) (by omega)
  rw [pow_succ _ t]
  exact pay ha hb hc (level_lower H F p c.alpha.le s (by omega))
    (ideal_pos c.size _ _ _) hu c.small hp

end
end Typical.Extensions
