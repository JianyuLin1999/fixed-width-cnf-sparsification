import InducedBudgets

/-!
# An inverse-polynomial failure probability for the simultaneous sharp theorem
-/
namespace Typical.Boxes
open Finset Filter Function
open scoped Classical Topology
noncomputable section
variable {I J K U V W X Y Z A B C D : Type} {k n s m b r u v d h l : ℕ}
variable {p q a c x y z t L M N H R δ ε η γ β θ : ℝ}
open Real Color Flagship.Projected Flagship.Grouping
variable [Fintype J] [DecidableEq J] [Fintype U] [DecidableEq U] [Fintype X] [DecidableEq X]


def Everywhere (L p ε δ : ℝ) (x : Edge n k → Bool) :=
  ∀ m : ℕ, large n k m δ → ∀ e : Fin m ↪ Fin n,
    Simultaneous L p ε (inducedBits e x)

theorem all_images (hk : 2 ≤ k) (hn : 3 ≤ n) (μ : Law Bool)
    (h : ∀ m : ℕ, 2*k ≤ m →
      (μ.iid _).Pr (fun x : Edge m k → Bool => ¬Simultaneous L p ε x) ≤
        (k*(m:ℝ)^k + 1) * (3*exp (-powerLoss m k δ))) :
    (μ.iid _).Pr (fun x : Edge n k → Bool => ¬Everywhere L p ε δ x) ≤ 2/n := by
  let ν := μ.iid (Edge n k)
  let bad := fun m (e : Fin m ↪ Fin n) (x : Edge n k → Bool) =>
    ¬ Simultaneous L p ε (inducedBits e x)
  let S := (range (n+1)).filter fun m => large n k m δ
  let Q := fun m x => ∃ e ∈ (univ:Finset (Fin m ↪ Fin n)), bad m e x
  have he : ∀ m ∈ S, ν.Pr (Q m) ≤ 1/(n:ℝ)^2 := by
    intro m hm
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hm
    have hm' : m ≤ n := by have := mem_range.mp h₁;omega
    apply (ν.pr_all univ (bad m)).trans
    apply le_trans _ (union_cost hn hk hm' h₂)
    rw [←card_univ,←nsmul_eq_mul,←sum_const]
    apply sum_le_sum
    intro e _
    have he := induced_law (k:=k) μ e (fun x => flag (¬ Simultaneous L p ε x))
    exact he.trans_le (h m h₂.1)
  refine le_trans ?_ ((ν.pr_all S Q).trans ((sum_le_sum he).trans ?_))
  · apply ν.pr_le
    intro x hx
    unfold Everywhere at hx
    push Not at hx
    obtain ⟨m,hl,e,hx⟩ := hx
    have hm : m ≤ n := by simpa using Fintype.card_le_of_injective e e.injective
    exact ⟨m,mem_filter.mpr ⟨mem_range.mpr (by omega),hl⟩,e,mem_univ _,hx⟩
  have hs : (S.card:ℝ) ≤ 2*n := by
    have h₁ : S.card ≤ n+1 := (card_filter_le _ _).trans (card_range _).le
    exact_mod_cast (show S.card ≤ 2*n by omega)
  rw [sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ 1/(n:ℝ)^2)).trans
  exact le_of_eq (by field_simp)

theorem uniform_entropy (hk : 2 ≤ k) (hp : 0 < p) (ho : p < 1) (he : 0 < ε) (hd : 0 < δ) :
    ∃ L : ℝ, 0 < L ∧ ∀ n : ℕ, 3 ≤ n →
      ((bitLaw p hp ho).iid _).Pr
        (fun x : Edge n k → Bool => ¬Everywhere L p ε δ x) ≤ 2/n := by
  obtain ⟨L,hL,h⟩ := simultaneous hk hp ho he hd
  exact ⟨L,hL,fun _ hn => all_images hk hn _ h⟩

theorem all_good (hk : 2 ≤ k) (hp : 0 < p) (ho : p < 1) (he : 0 < ε) (hd : 0 < δ) :
    ∃ L : ℝ, 0 < L ∧ Tendsto (fun n : ℕ => ((bitLaw p hp ho).iid (Edge n k)).Pr
      (Everywhere L p ε δ)) atTop (𝓝 1) := by
  obtain ⟨L,hL,h⟩ := uniform_entropy hk hp ho he hd
  have ht : Tendsto (fun n : ℕ => ((bitLaw p hp ho).iid _).Pr
      (fun x : Edge n k → Bool => ¬Everywhere L p ε δ x)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      (Eventually.of_forall fun _ => Law.pr_nn _ _) (eventually_atTop.2 ⟨3,h⟩)
  refine ⟨L,hL,?_⟩
  simpa [Law.pr_not] using (tendsto_const_nhds (x:=(1:ℝ))).sub ht

end
end Typical.Boxes
