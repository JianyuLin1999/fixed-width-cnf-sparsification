import BarrierCoin

/-!
# Removing a point for each present cover element
-/
namespace Flagship.Containers.Routing.RatioBound.Barrier
open Finset Function Fragments Sprinkle Expansion
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B L K : Graph V} {W X Y S E F U T P I C D : Finset V}
variable {q p x y t a δ b u c z M R d₀ w : ℝ} {m k n r i h s l j d : ℕ} {v : V}

theorem remove (hg : Covers G (family W D k s)) (X : Finset V) :
    (∑ v ∈ W, if ({v} : Finset V) ⊆ X then (1:ℝ) else 0) ≤
      k + ∑ E ∈ G, if E ⊆ X then (1:ℝ) else 0 := by
  let F := G.filter fun E => E ⊆ X
  have h : ∀ E ∈ F, ∃ v : V, v ∈ E :=
    fun E he => (hg.2 E (mem_filter.mp he).1).1
  let P := F.attach.image fun E => (h E.val E.property).choose
  have hp : P.card ≤ F.card := card_image_le.trans (by rw [card_attach])
  have ht : ((X ∩ W) \ P).card < k := by
    by_contra! hb
    obtain ⟨T,hT⟩ := powersetCard_nonempty.mpr hb
    obtain ⟨hs,hh⟩ := mem_powersetCard.mp hT
    have hu := hs.trans sdiff_subset
    obtain ⟨E,he,hE⟩ := hg.1 T (central
      (mem_powersetCard.mpr ⟨hu.trans inter_subset_right,hh⟩) _ _)
    have hF : E ∈ F := mem_filter.mpr ⟨he,hE.trans (hu.trans inter_subset_left)⟩
    have ha := mem_sdiff.mp (hs (hE (h E hF).choose_spec))
    exact ha.2 (mem_image.mpr ⟨⟨E,hF⟩,mem_attach _ _,rfl⟩)
  have hh : (X ∩ W).card ≤ k + F.card := by
    have := card_le_card_sdiff_add_card (s:=X ∩ W) (t:=P)
    omega
  have h₁ : (W.filter fun v => ({v} : Finset V) ⊆ X) = X ∩ W := by
    ext v;simp [and_comm]
  rw [←sum_filter,←sum_filter,h₁,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
    mul_one,mul_one]
  exact_mod_cast hh

theorem lower_bill (hp : 0 ≤ q) (hu : q ≤ 1) (hs : s+2 ≤ k) (W D : Finset V) :
    Heavy q (q*W.card-k) (family W D k s) := by
  intro G hg
  have hh := compare (W:=W ∪ D) hp hu (fun X _ => remove hg X)
  have h₁ : coin (W ∪ D) q (fun X =>
      ∑ v ∈ W, if ({v} : Finset V) ⊆ X then (1:ℝ) else 0) = q*W.card := by
    rw [distributed W _ _ (fun v X => if ({v} : Finset V) ⊆ X then 1 else 0)]
    calc
      _ = ∑ _ ∈ W, q := by
        apply sum_congr rfl
        intro v hv
        rw [present (singleton_subset_iff.mpr (mem_union_left _ hv)),card_singleton,pow_one]
      _ = _ := by rw [sum_const,nsmul_eq_mul,mul_comm]
  have h₂ : coin (W ∪ D) q (fun X =>
      ∑ E ∈ G, if E ⊆ X then (1:ℝ) else 0) = bill q G := by
    rw [distributed G _ _ (fun E X => if E ⊆ X then 1 else 0),bill_sum]
    apply sum_congr rfl
    intro E he
    obtain ⟨T,ht,hE⟩ := (hg.2 E he).2
    exact present (hE.trans (rank hs W D T ht).2.1) _
  have h₃ (f : Finset V → ℝ) : coin (W ∪ D) q (fun X => k + f X) =
      k + coin (W ∪ D) q f := by
    have h₀ := flat (W ∪ D) q k
    simp only [coin,mul_add,sum_add_distrib] at *
    rw [h₀]
  rw [h₁,h₃,h₂] at hh
  linarith

end
end Flagship.Containers.Routing.RatioBound.Barrier
