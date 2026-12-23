import LiftOneBlock

/-!
# Paying for many distinct target blocks without listing packet unions
-/
namespace Flagship.Folded
open Finset Filter Function Rate
open scoped Classical Topology
noncomputable section
variable {p K d m n h u r L J a b t w l N M R C : ℕ}
variable {q B δ α ε ρ x : ℝ}
open Binary
variable [Fact p.Prime] {γ : ZMod p}
variable {D : Finset (ZMod p)} {Z : Fin M → Finset (Point p K)} {e : Fin h → Point p K}
variable {A S : Finset (Fin h)} {U : Finset (Fin M)} {i j : Fin m}
variable {f : Fin h → Fin m × Fin h}
variable {W W' : Finset (Fin m → Fin M)} {I : Finset (Fin m)} {Y : Alphabet h M}

/-- Only the hitting field of Regular is used to group inverse images.
Point and pair frequencies below have their trivial bounds. -/
theorem Base.hitting (ha : Base Z D e t u a) (ht : 0 < t)
    (hn : p^K ≤ 4*h) (hr : 1/(t:ℝ) ≤ ρ) :
    Regular (letters D Z e) (M+h) M ρ := by
  have hh : ∀ P : Finset (Fin h) → Prop, freq (letters D Z e) P ≤ M := fun _ =>
    (card_le_univ _).trans_eq (Fintype.card_fin _)
  refine ⟨fun _ => ((card_le_univ _).trans_eq (Fintype.card_fin _)).trans
    (Nat.le_add_left _ _),fun _ => hh _,fun _ _ _ => (hh _).trans (Nat.le_add_right _ _),?_⟩
  intro A hl
  rw [← freq_card]
  apply le_trans (ha.avoid ?_) hn
  have h₁ := (mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg h)).trans hl
  rw [one_div,inv_mul_le_iff₀ (by positivity)] at h₁
  exact_mod_cast h₁

theorem Base.diffuse (ha : Base Z D e t u a) (hf : Flat I W q)
    (hw : W.Nonempty) (hi : i ∈ I) (hs : Tolls K h M D.card p a t q)
    (he : Queries (letters D Z e) I W i A f) (hS : S ⊆ A)
    (hn : ∀ v ∈ S, (f v).1 ≠ i)
    (hy : Regular (letters D Z e) (M+h) M ρ) (hr : 0 < ρ*h)
    (ht : ∀ j, ((S.filter fun v => (f v).1 = j).card:ℝ) < ρ*h) :
    (S.card:ℝ) < 2*K*(ρ*h) := by
  by_contra! hc
  obtain ⟨U,hU,hu⟩ := hy.group hr hc ht
  obtain ⟨b,hb,hbig⟩ := frequent hf hw hi hU hs.fixed.nn
    (hs.many _ (le_max_right _ _))
  let W' := W.filter fun w => w i = b
  let B := outputs (letters D Z e) (fun v => (f v).1) S b
  have hJ : B ⊆ I := by
    intro j hj
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hj
    exact he.free v (hS (mem_inter.mp hv).1)
  have hN : i ∉ B := by
    intro hh
    obtain ⟨v,hv,he'⟩ := mem_image.mp hh
    exact hn _ (mem_inter.mp hv).1 he'
  have hd : ∀ j ∈ B, (supportAt W' j).card ≤ D.card*p*a := by
    intro j hj
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hj
    obtain ⟨hs',hy'⟩ := mem_inter.mp hv
    apply ha.support (v := (f v).2)
    exact fun w hw => he.rescue v (hS hs') w (mem_filter.mp hw).1
      (by rw [(mem_filter.mp hw).2]; exact hy')
  have hq := hs.fixed.nn
  have hu' : ((D.card*p*a:ℕ):ℝ)*q ≤ 1 := by
    linarith only [hs.fixed.two,show 0 ≤ ((D.card*p*a:ℕ):ℝ)*q by positivity]
  have hl := (hf.source hq (show W' ⊆ W from filter_subset _ _) hi
    (fun _ hw => (mem_filter.mp hw).2) hJ hN hd).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by positivity) hu' (hu b hb))
        (by positivity))
  rw [mul_add,← mul_assoc (W.card:ℝ) q,← mul_assoc (W.card:ℝ) q] at hbig
  exact hbig.not_ge (hl.trans (le_add_of_nonneg_left (by positivity)))

end
end Flagship.Folded
