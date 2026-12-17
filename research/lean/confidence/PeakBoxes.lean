import PeakOccurrence

/-!
# Complete multipartite examples with prescribed block sizes
-/
namespace Flagship.Containers.Routing.Precision
open Finset Function Fragments Profile Pivotal
open scoped Classical
noncomputable section
variable {V I J : Type*} [DecidableEq V] [DecidableEq I] [DecidableEq J]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v : V}
variable {w : V → ℝ} {f g : Finset V → ℝ} {a b c t u q p x y z δ L r₀ T : ℝ}
variable {i j k d m n l h r : ℕ} {π : V → I} {P : I → V → Prop}
variable {s M B₀ C ε α β : ℝ} {w' : V → ℝ} {P : Graph V → Prop}
variable {γ ρ θ ξ η ζ μ σ : ℝ}

open scoped FinsetFamily

theorem fresh (W : Finset ℕ) (n : ℕ) : ∃ U, Disjoint W U ∧ U.card = n := by
  let m := W.sup id + 1
  refine ⟨Ico m (m+n),disjoint_left.mpr ?_,by simp⟩
  intro v hv hu
  have hh := (mem_Ico.mp hu).1
  have hc : v ≤ W.sup id := le_sup (f:=id) hv
  unfold m at hh
  omega

theorem sites_rank (W : Finset V) : ranked (singles W) W 1 := by
  intro F hF
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hF
  exact ⟨singleton_nonempty _,singleton_subset_iff.mpr hv,le_of_eq (card_singleton _)⟩

theorem boxes (hq : 0 < q) (hT : 0 ≤ T) (hu : T ≤ 1)
    (hm : T ≤ m*q) (hn : 1 ≤ n*q) (i : ℕ) :
    ∃ (W : Finset ℕ) (H : Graph ℕ), ranked H W (i+1) ∧ Cert H W (fun _ => q) T ∧
      ∀ c t : ℝ, 1-survive H W (fun _ => c) t =
        (1-Real.exp (-(t*(m*c))))*(1-Real.exp (-(t*(n*c))))^i := by
  induction i with
  | zero =>
    refine ⟨range m,singles (range m),sites_rank _,sites_cert (fun _ => hq) hT hu ?_,?_⟩
    · simpa using hm
    intro c t
    rw [all_single]
    simp
  | succ i ih =>
    obtain ⟨W,H,hr,hc,ha⟩ := ih
    obtain ⟨U,hd,hU⟩ := fresh W n
    have he : Cert (singles U) U (fun _ => q) 1 :=
      sites_cert (fun _ => hq) zero_le_one le_rfl (by simpa [hU])
    refine ⟨W ∪ U,H ⊻ singles U,joined_rank hd hr (sites_rank _),?_,?_⟩
    · simpa using joined_cert hd hr (sites_rank _) (fun _ => hq) hc he zero_le_one
    intro c t
    rw [occurs hd hr (sites_rank _),ha,all_single,pow_succ,mul_assoc]
    simp [hU]

theorem time_coin (hw : p < 1) (H : Graph V) (W : Finset V) :
    survive H W (fun _ => (1:ℝ)) (-Real.log (1-p)) = coin W p (okay H) := by
  rw [law_formula]
  simp only [mul_one,neg_neg,Real.exp_log (sub_pos.mpr hw),sub_sub_cancel]
  unfold independent_probability coin
  refine sum_congr rfl fun X hx => ?_
  rw [prod_const,prod_const,card_sdiff_of_subset (mem_powerset.mp hx)]

theorem exact_boxes (hq : 0 < q) (hT : 0 ≤ T) (hu : T ≤ 1)
    (hm : T ≤ m*q) (hn : 1 ≤ n*q) (i : ℕ) :
    ∃ (W : Finset ℕ) (H : Graph ℕ), ranked H W (i+1) ∧
      (∀ G, Covers G H → T ≤ ∑ F ∈ G, q^F.card) ∧
      ∀ p : ℝ, p < 1 → 1-coin W p (okay H) = (1-(1-p)^m)*(1-(1-p)^n)^i := by
  obtain ⟨W,H,hr,hc,hf⟩ := boxes hq hT hu hm hn i
  refine ⟨W,H,hr,?_,?_⟩
  · intro G hg
    simpa only [Fragments.price,prod_const] using affordable hr hc hg
  intro p hp
  rw [←time_coin hp,hf]
  simp only [mul_one,neg_mul,neg_neg,mul_comm (Real.log _),Real.exp_nat_mul,
    Real.exp_log (sub_pos.mpr hp)]

end
end Flagship.Containers.Routing.Precision
