import ShadedMass

/-!
# Weighted blocks restricted to a host-adapted subgraph

The small exceptional family F may itself depend on this subgraph. The
test weight can refer to another graph Z, such as the complement of a
region computed from the subgraph.
-/
namespace Typical.Escape
open Finset Extensions Blocks Signal
open scoped Classical
noncomputable section
variable {n k p Q t : ℕ} {D H Z : Graph n k} {X : Point n} {F : Finset (Point n)}
variable {a h σ s b b₀ : ℝ}

theorem grows_sub (hd : D ⊆ H) (X : Point n) (p : ℕ) : grows D X p ⊆ grows H X p := by
  intro U hU
  obtain ⟨hc,hx,hu⟩ := mem_grows.mp hU
  exact mem_grows.mpr ⟨hc,hx,hu.trans hd⟩

theorem grows_clique (hk : 0 < k) (D : Graph n k) (X : Point n) (p : ℕ) :
    grows D X p ⊆ layer p D := by
  rw [← grows_empty hk]
  exact grows_anti (empty_subset _)

theorem pay_with_room {M N w y x g u : ℝ}
    (h₁ : w+N*u ≤ (x+N*(s/8))*u + y)
    (h₂ : y ≤ (1+2*σ)^p*M*u)
    (h₃ : Trials.Around (3^p*h) M N)
    (h₄ : x/M+s ≤ g) (hm : 0 < M) (hu : 0 ≤ u)
    (h₅ : 3^p*h ≤ 1) (hp : Payment k p h σ s b₀) :
    w ≤ M*(u*g) ∧ w ≤ M*(u*(g-s/4)) := by
  have hz := hp.offset
  have hn : N ≤ 2*M := by linarith [h₃.2,mul_le_mul_of_nonneg_right h₅ hm.le]
  have hl : M - s/4*M ≤ N := by linarith [h₃.1,mul_le_mul_of_nonneg_right hp.tiny hm.le]
  have hx : x + s*M ≤ g*M := by
    have := mul_le_mul_of_nonneg_right h₄ hm.le
    rwa [add_mul,div_mul_cancel₀ _ hm.ne'] at this
  have hy := mul_le_mul_of_nonneg_right hp.drift hm.le
  have hc : (x+N*(s/8)) + (1+2*σ)^p*M - N ≤ M*(g-s/4) := by
    linarith [mul_le_mul_of_nonneg_right hn hz.le]
  have hh : w ≤ M*(u*(g-s/4)) := by linarith [mul_le_mul_of_nonneg_right hc hu]
  exact ⟨hh.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (by linarith) hu) hm.le),hh⟩

theorem weighted_subset (c : Control H p Q h a σ) (hd : D ⊆ H) (hb : 0 ≤ b)
    (hp : Payment k p h σ s b₀) (hq : X.card+p+p*(t+1) ≤ Q)
    (hw : ∀ U ∈ layer p D, U ∉ F → weight Z b 1 U ≤ s/8) :
    (∑ U ∈ grows D X p, weight Z b 1 U * level H F p Q a s (X ∪ U)^t) ≤
      ideal n k X.card p * level H F p Q a s X^(t+1) := by
  let T := grows H X p
  let S := grows D X p
  let f := fun U => level H F p Q a s (X ∪ U)^t
  let w := fun U => if U ∈ S then weight Z b 1 U else 0
  let u := level H F p Q a s X ^ t
  have hs := hp.offset.le
  have hu : 0 ≤ u := pow_nonneg (level_nonneg H F p c.alpha.le hs (by omega)) _
  have hw₀ (U) (_hu : U ∈ T) (hU : U ∉ F) : w U ≤ s/8 := by
    unfold w
    split
    · next hm => exact hw _ (grows_clique c.hk D X p hm) hU
    · positivity
  have ha := weighted_max T F w f
    (fun U _ => by unfold w; split; exact weight_le_one Z hb 1 U; norm_num)
    (fun U _ => by unfold w; split; exact (weight_pos Z b 1 U).le; exact le_rfl)
    (by positivity : 0 ≤ s/8) hw₀ hu
  have he : (∑ U ∈ T, w U*f U) = ∑ U ∈ S, weight Z b 1 U*f U := by
    simp only [w,ite_mul,zero_mul,sum_ite_mem,inter_eq_right.mpr (show S ⊆ T from grows_sub hd X p)]
  rw [he] at ha
  have hh := c.iterate (d:=p) (t:=t) F hs hu hq
  rw [floorPower,max_self] at hh
  have hc := c.rows.growth c.hk c.size c.nonneg c.one (X:=X) (p:=p) (by omega)
  rw [pow_succ _ t]
  exact (pay_with_room ha hh hc (level_lower H F p c.alpha.le s (by omega))
    (ideal_pos c.size _ _ _) hu c.small hp).1

theorem marked_prefix (c : Control H p Q h a σ) (hd : D ⊆ H) (hb : 0 ≤ b)
    (hw : ∀ U ∈ layer p D, U ∉ F → weight Z b 1 U ≤ s/8)
    (hp : Payment k p h σ s b₀) (hq : X.card+p*t+p ≤ Q) :
    ((p*t).factorial:ℝ) * (∑ U ∈ grows D X (p*t), weight Z b t U) ≤
      Extensions.volume n k X.card (p*t) * level H F p Q a s X ^ t := by
  induction t generalizing X with
  | zero => simp [weight]
  | succ t ih =>
    have hj : k ≤ p*t ∨ t = 0 := by
      by_cases ht : t = 0
      · exact Or.inr ht
      exact Or.inl (c.width.trans (Nat.le_mul_of_pos_right p (Nat.pos_of_ne_zero ht)))
    have h₁ := block_step Z b c.width hj
      (fun _ hU => (mem_grows.mp hU).1) (grows_split D X p (p*t))
    have h₂ := weighted_subset (X:=X) (t:=t) c hd hb hp (by omega) hw
    rw [Nat.mul_succ,Nat.add_comm (p*t) p,volume_add]
    apply h₁.trans
    let f := fun U => weight Z b 1 U * level H F p Q a s (X ∪ U)^t
    have hrow (U) (hU : U ∈ grows D X p) :
        weight Z b 1 U *
        (((p*t).factorial:ℝ) * ∑ T ∈ grows D (X ∪ U) (p*t), weight Z b t T) ≤
        Extensions.volume n k (X.card+p) (p*t) * f U := by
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

theorem marked_root (c : Control H p Q h a σ) (hd : D ⊆ H) (hb : 0 ≤ b)
    (hw : ∀ U ∈ layer p D, U ∉ F → weight Z b 1 U ≤ s/8)
    (hp : Payment k p h σ s b₀) (hq : p*t+p ≤ Q) :
    ((p*t).factorial:ℝ) * (∑ U ∈ layer (p*t) D, weight Z b t U) ≤
      Extensions.volume n k 0 (p*t) * level H F p Q a s ∅ ^ t := by
  simpa only [grows_empty c.hk,card_empty] using
    marked_prefix (X:=∅) (t:=t) c hd hb hw hp (by simpa using hq)

end
end Typical.Escape
