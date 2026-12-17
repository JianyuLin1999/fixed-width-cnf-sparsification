import SharedTarget

/-!
# A flat section cannot rescue a positive fraction of a block
-/
namespace Flagship.Binary
open Finset Filter Function Rate
open scoped Classical Topology
noncomputable section
variable {n m k r h a b d l u t s M N K T : ℕ} {p q ε ρ δ α β x y C D R : ℝ}
variable {B : ℝ} {W Z : Finset (Fin m → Fin M)} {I J L : Finset (Fin m)} {Y : Alphabet h M}


variable {i : Fin m} {A : Finset (Fin h)} {f : Fin h → Fin m × Fin h}

theorem Queries.scarce (he : Queries Y I W i A f) (hf : Flat I W q) (hw : W.Nonempty)
    (hi : i ∈ I) (hy : Regular Y N a ρ) (hs : Slack h M N a T q)
    (hp : 0 < ρ*h) :
    (A.card:ℝ) < (2*T+1)*(ρ*h) := by
  let D := A.filter fun v => (f v).1 ≠ i
  have hl := he.local_small hf hw hi hy hs
  by_contra! hlarge
  have hd : 2*T*(ρ*h) ≤ (D.card:ℝ) := by
    have heq := Nat.cast_add (R:=ℝ) (A.filter (fun v => (f v).1 = i)).card D.card
    rw [card_filter_add_card_filter_not] at heq
    linarith only [hl,hlarge,heq]
  have ht : ∀ y, ((D.filter fun v => f v = y).card:ℝ) < ρ*h := fun y =>
    lt_of_le_of_lt (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (filter_subset _ _))))
      (he.fiber_small hf hw hi hy hs hp y)
  obtain ⟨R,hr,hgroup⟩ := hy.group hp hd ht
  obtain ⟨b,hb,hcost⟩ := hf.frequent hw hi hs hr
  refine (not_le.mpr hcost) (hf.targets hy hs hi (filter_subset _ _)
    (b₀ := b) (fun _ h => (mem_filter.mp h).2) (hgroup b hb) ?_)
  intro y hy
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
  obtain ⟨hv,hz⟩ := mem_inter.mp hv
  obtain ⟨ha,hn⟩ := mem_filter.mp hv
  refine ⟨he.free _ ha,hn,fun w hw => he.rescue _ ha w (mem_filter.mp hw).1 ?_⟩
  rwa [(mem_filter.mp hw).2]

theorem Flat.can_avoid (hf : Flat I W q) (hw : W.Nonempty) (hy : Regular Y N a ρ)
    (hs : Slack h M N a T q) {D : Finset (Fin m × Fin h)}
    (hd : D.card ≤ 2) (hi : ∀ p ∈ D, p.1 ∈ I) :
    ∃ w ∈ W, ∀ p ∈ D, ¬knows Y w p := by
  by_contra! hbad
  let A := fun p : Fin m × Fin h => W.filter fun w => p.2 ∈ Y (w p.1)
  have hsub : W ⊆ D.biUnion A := by
    intro w hw
    obtain ⟨p,hp,hk⟩ := hbad w hw
    exact mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨hw,hk⟩⟩
  have hl := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card hsub).trans card_biUnion_le)
  rw [Nat.cast_sum] at hl
  have hu := hl.trans (sum_le_sum (g := fun _ => W.card*q*a) (fun p hp => hf.member_bound hy (hi p hp) p.2))
  rw [sum_const,nsmul_eq_mul] at hu
  have hq := hs.nn
  have hh := hu.trans (mul_le_mul_of_nonneg_right (show (D.card:ℝ) ≤ 2 by exact_mod_cast hd)
    (by positivity))
  have hv := mul_lt_mul_of_pos_left hs.two (Nat.cast_pos (α:=ℝ) |>.mpr (card_pos.mpr hw))
  linarith only [hh,hv]

end
end Flagship.Binary
