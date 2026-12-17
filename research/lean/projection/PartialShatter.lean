import RestrictedSlots

/-!
# Unconditional mass after summing the frozen coordinates
-/
namespace Robust.Explicit
open Finset
open scoped Classical
noncomputable section
variable {I V X : Type} {d r k g w : ℕ}

open Flagship.Projected.Slots
variable {L : Type} [Fintype I] [Fintype L] [DecidableEq I] [DecidableEq L]
    {p p' : L → ℝ} {m g₀ b : ℝ}

theorem split_slots (p : L → ℝ) (G : Finset I) (A : Finset (I → L)) (z : L) :
    ∑ a : ↥Gᶜ → L, Flagship.Projected.Slots.mass p A G (setAt (fun _ => z) Gᶜ a) =
      ∑ w ∈ A, wt p w := by
  have h := split_mass (subset_univ Gᶜ) p A (fun _ => z)
  rw [show univ \ Gᶜ = G by ext; simp] at h
  rw [h]
  simp [Flagship.Projected.Slots.mass,Fits]

omit [DecidableEq L] in
theorem norm_slots (hp : ∑ l, p l = 1) :
    ∑ w : I → L, wt p w = 1 := by
  unfold wt
  rw [← Fintype.prod_sum (fun (_ : I) l => p l)]
  simp [hp]

theorem partial_bound (A E : Finset (I → L)) (T : Finset L) (G : Finset I) (d r : ℕ) (z : L)
    (hd : 0 < d) (hT : ∃ a ∈ T, ∃ b ∈ T, a ≠ b)
    (hp : ∀ l, 0 ≤ p l) (ht : ∑ l, p l = 1) (hp' : ∀ l, p l ≤ p' l)
    (hg : 1 ≤ g₀) (hz : g₀ ≤ p' z)
    (hm : 0 ≤ m) (hm1 : m ≤ 1) (hmT : ∀ l ∈ T, m ≤ p l)
    (hb : 0 ≤ b) (hb1 : b ≤ 1) (hbd : 1 - m^d ≤ b^d)
    (hstar : ∀ s ⊆ G, ∀ u, r < s.card → Shatters A T d s u → stars u s z ∈ E) :
    (∑ w ∈ A, wt p w) ≤ b^(G.card-r) + (∑ w ∈ E, wt p' w)/g₀^r := by
  have h (u : I → L) :
      Flagship.Projected.Slots.mass p A G u ≤
        b^(G.card-r)*Flagship.Projected.Slots.mass p univ G u +
          Flagship.Projected.Slots.mass p' E G u/g₀^r := by
    rw [← section_mass p A G u]
    exact shattering_bound _ E T d r z hp ht hp' hg hz hm hm1 hmT hb hb1 hbd
      (fun _ _ hr hs => hstar _ (shatter_inside hd hT hs) _ hr
        (shatter_sub hs (filter_subset _ _))) _ _
  have hh := sum_le_sum (s:=univ) (fun a _ => h (setAt (fun _ => z) Gᶜ a))
  rwa [sum_add_distrib,← mul_sum,← sum_div,split_slots,split_slots,split_slots,
    norm_slots ht,mul_one] at hh

end
end Robust.Explicit
