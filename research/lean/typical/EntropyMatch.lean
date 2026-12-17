import EntropyLower

/-!
# The sharp interval and its two representation semantics
-/
namespace Typical.Boxes
open Finset Filter Function
open scoped Classical Topology
noncomputable section
variable {I J K U V W X Y Z A B C D : Type} {k n s m b r u v d h l : ℕ}
variable {p q a c x y z t L M N H R δ ε η γ β θ : ℝ}
open Real Color Flagship.Projected Flagship.Grouping
variable [Fintype J] [DecidableEq J] [Fintype U] [DecidableEq U] [Fintype X] [DecidableEq X]


def depth (n k b : ℕ) := log ((min b (n^k) : ℕ)/ (n:ℝ))
def Interval (b : ℕ) (L p ε : ℝ) (x : Edge n k → Bool) :=
  Success b (k*L) (entropy p+ε) x ∧ ¬Low b k L (entropy p-ε) x

theorem depth_eq (hk : 1 ≤ k) (hn : 1 ≤ n) (hb : 0 < depth n k b) :
    (n:ℝ)*exp (depth n k b) = (↑(min b (n^k)):ℝ) ∧
    exp (depth n k b) ≤ (n:ℝ)^(k-1) := by
  have hm : 0 < min b (n^k) := by
    by_contra! h
    have hh : min b (n^k) = 0 := by omega
    simp [depth,hh] at hb
  have he : (n:ℝ)*exp (depth n k b) = (↑(min b (n^k)):ℝ) := by
    rw [depth,exp_log (by positivity),mul_div_cancel₀ _ (by positivity)]
  refine ⟨he,?_⟩
  apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ) by exact_mod_cast hn)
  rw [he,←pow_succ',Nat.sub_add_cancel hk]
  exact_mod_cast min_le_right _ _

theorem Interval.clauses {x : Edge n k → Bool} (h : Interval b L p ε x)
    {Y : Type} {F : CNF (Fin n ⊕ Y)} (hw : Width F k)
    (ha : (Flagship.Projected.active F).card ≤ b)
    (he : Proj F = {y | Sat (formula x) y}) :
    (entropy p-ε)*n.choose k < F.card*((k:ℝ)*L) := by
  by_contra! hc
  exact h.2 ⟨Y,F,hw,ha,he,by rwa [same_price]⟩

theorem Interval.build {x : Edge n k → Bool} (h : Interval b L p ε x) (hL : 0 ≤ L) :
    ∃ (Y : Type) (_ : Fintype Y) (F : CNF (Fin n ⊕ Y)),
      Fintype.card Y ≤ b ∧ Width F k ∧ Proj F = {y | Sat (formula x) y} ∧
      (3 ≤ k → Flagship.Projected.Unique F) ∧
      F.card*((k:ℝ)*L) ≤ (entropy p+ε)*n.choose k := by
  obtain ⟨m,hm,Y,fy,F,hY,hF,hw,hs,hu⟩ := h.1
  exact ⟨Y,fy,F,hY,hw,hs,hu,(mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr hF) (by positivity : 0 ≤ (k:ℝ)*L)).trans hm⟩

theorem entropy_match (hk : 2 ≤ k) (hp : 0 < p) (ho : p < 1) (he : 0 < ε) (hg : 0 < γ) :
    ∃ L₀ : ℝ, 0 < L₀ ∧ entropy p ≤ L₀ ∧
    ∀ n b : ℕ, 2*k ≤ n → L₀ ≤ depth n k b →
      ((bitLaw p hp ho).iid _).Pr
        (fun x : Edge n k → Bool => ¬Interval b (depth n k b) p ε x) ≤
        3 * exp (-((n.choose k:ℝ)/exp (γ*depth n k b))) := by
  obtain ⟨c,hc,hl⟩ := entropy_lower (show 1 ≤ k by omega) le_rfl hp ho he
  have hu := entropy_upper hk hp ho he hg
  have ht := (tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hg)).eventually
    (eventually_ge_atTop (1/c))
  obtain ⟨L₀,hL⟩ := eventually_atTop.1
    (hl.and (hu.and (ht.and (eventually_ge_atTop (entropy p)))))
  have hh := (hL L₀ le_rfl).2.2.2
  have h0 := (entropy_pos hp ho).trans_le hh
  refine ⟨L₀,h0,hh,?_⟩
  intro n b hn hb
  have hn' : 1 ≤ n := by omega
  obtain ⟨h₁,h₂,h₃,_⟩ := hL _ hb
  obtain ⟨hv,hw⟩ := depth_eq (k:=k) (by omega) hn' (h0.trans_le hb)
  have ha := h₁ n b hn hv.symm.le
  have hf := h₂ n b hn' hw (hv.le.trans (Nat.cast_le.mpr (min_le_left _ _)))
  let μ := (bitLaw p hp ho).iid (Edge n k)
  refine le_trans ?_ ((μ.pr_union _ _).trans ((add_le_add hf ha).trans ?_))
  · apply Law.pr_le
    intro x hx
    exact or_iff_not_imp_left.mpr (fun h => by_contra (fun h' => hx ⟨not_not.mp h,h'⟩))
  change 1/c ≤ exp (γ*depth n k b) at h₃
  rw [div_le_iff₀ hc] at h₃
  have hx : exp (-c*n.choose k) ≤ exp (-((n.choose k:ℝ)/exp (γ*depth n k b))) := by
    rw [exp_le_exp,neg_mul,neg_le_neg_iff,div_le_iff₀ (exp_pos _)]
    linarith [mul_le_mul_of_nonneg_right h₃ (Nat.cast_nonneg (α:=ℝ) (n.choose k))]
  linarith

end
end Typical.Boxes
