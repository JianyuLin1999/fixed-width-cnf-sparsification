import SoftTwin

/-!
# A necessary cost bound for a pointwise trace test
-/
namespace Flagship.Containers.Routing.Soft.Families
open Finset Function Fragments Shadow Pivotal Traces
open scoped Classical
noncomputable section
variable {V U : Type} [DecidableEq V] [DecidableEq U] {H A C G : Graph V}
variable {W X Y Z E F S T P R D : Finset V} {v : V}
variable {a b t x q u c y w δ : ℝ} {k n m d r l : ℕ}

/-- The short neighbors of each edge, counted only at intersections of size at least two. -/
def Limited (A : Graph V) (q b : ℝ) :=
  ∀ E ∈ A, ∀ (C : Graph V) (k : ℕ), (∀ F ∈ C,
    F ∈ A ∧ E ≠ F ∧ 2 ≤ (E ∩ F).card ∧ F.card ≤ k) →
      C.card*q^k ≤ b*E.card

theorem Limited.sub (h : Limited H q b) (hs : A ⊆ H) : Limited A q b := by
  intro E he C k hc
  exact h E (hs he) C k fun F hf => ⟨hs (hc F hf).1,(hc F hf).2⟩

theorem fee_ge (hb : Based H W) (hf : F ∈ H) (hs : P ⊆ F)
    (hq : 0 ≤ q) (hu : q ≤ 1) : q^F.card ≤ fee q H P := by
  obtain ⟨G,hc,hg,_⟩ := Half.optimal (Traces.based hb P) q
  obtain ⟨T,ht,hs'⟩ := hc.1 F (mem_filter.mpr ⟨hf,hs⟩)
  rw [fee,←hg,bill_sum]
  exact (pow_le_pow_of_le_one hq hu (card_le_card hs')).trans
    (single_le_sum (f:=fun S => q^S.card) (fun _ _ => by positivity) ht)

theorem neighbors (hb : Based H W) (ht : Twin H) (he : E ∈ H)
    (hq : 0 < q) (hu : q ≤ 1) (hw : 0 < w)
    (hc : ∀ F ∈ C, F ∈ H ∧ E ≠ F ∧ 2 ≤ (E ∩ F).card ∧ F.card ≤ k) :
    C.card*q^k ≤ w*kernel H q w E := by
  let f := fun F => E ∩ F
  have hi : Set.InjOn f C := by
    intro F hf G hg h
    obtain ⟨hf,h₁,h₂,_⟩ := hc F hf
    obtain ⟨hg,h₃,_⟩ := hc G hg
    exact ht.unique E he F hf G hg h₁ h₃ h₂ (h.le.trans inter_subset_right)
  have hs : C.image f ⊆ E.powerset.erase ∅ := by
    intro P hp
    obtain ⟨F,hf,rfl⟩ := mem_image.mp hp
    exact mem_erase.mpr ⟨(card_pos.mp (lt_of_lt_of_le (by decide) (hc F hf).2.2.1)).ne_empty,
      mem_powerset.mpr inter_subset_left⟩
  let g := fun P : Finset V => fee q H P / w^P.card
  have hm := sum_le_sum_of_subset_of_nonneg (f:=g) hs (fun P _ _ =>
    div_nonneg (Half.cost_nn (Traces.based hb P) hq.le) (pow_nonneg hw.le _))
  rw [sum_image hi] at hm
  rw [kernel,←mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hm (mul_self_nonneg _))
  rw [mul_sum,←nsmul_eq_mul,←sum_const]
  refine sum_le_sum fun F hf => ?_
  obtain ⟨hf,h₁,h₂,h₃⟩ := hc F hf
  have h : (f F).card = 2 := le_antisymm (ht.two _ he _ hf h₁) h₂
  unfold g
  rw [h,←sq,mul_div_cancel₀ _ (by positivity)]
  exact (pow_le_pow_of_le_one hq.le hu h₃).trans (fee_ge hb hf inter_subset_right hq.le hu)

end
end Flagship.Containers.Routing.Soft.Families
