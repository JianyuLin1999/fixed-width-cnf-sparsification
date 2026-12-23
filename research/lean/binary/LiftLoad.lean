import LiftOriginal

/-!
# The degree deficit of a projected piece on a flat section
-/
namespace Flagship.Binary.Lift
open Finset Filter Function Rate
open scoped Classical Topology
noncomputable section
variable {n m k r h a b d l t s M N K T : ℕ} {p q ε ρ δ α β x y C D R B : ℝ}
variable {W Z : Finset (Fin m → Fin M)} {I J L : Finset (Fin m)} {Y : Alphabet h M}
variable {i j : Fin m} {v u : Fin h} {G : CNF (m*h)} {w z : Fin m → Fin M}
variable {g : (Fin m → Fin M) → Assignment b} {A : Finset (Fin b)}
variable {V : Existential.Piece (m*h) b}

structure Family (Y : Alphabet h M) (V : Existential.Piece (m*h) b)
    (W : Finset (Fin m → Fin M)) (g : (Fin m → Fin M) → Assignment b)
    (I : Finset (Fin m)) (A : Finset (Fin b)) (q D : ℝ) : Prop where
  width : Projected.Width V 2
  sound : Projected.Proj V ⊆ sol (input m Y)
  nonempty : W.Nonempty
  models : ∀ w ∈ W, Projected.Sat V (lifted Y g w)
  frozen : Frozen I W
  pinned : Pinned g A W
  flat : Flat I W q
  loose : Loose g A W D

theorem Family.point_degree (hf : Family Y V W g I A q D) (hy : ∀ v, (closeSet Y v).card ≤ d)
    (hv : v ∉ exceptions Y I W i) :
    h ≤ degree (Existential.observed V ∩ input m Y) (pos i v) + (exceptions Y I W i).card + d +
      (opponents Y W g A i v).card := by
  let E := exceptions Y I W i ∪ closeSet Y v ∪ opponents Y W g A i v
  have hh : (univ \ E).card ≤ degree (Existential.observed V ∩ input m Y) (pos i v) := by
    apply card_le_card_of_injOn (clause i v)
    · intro u hu
      have hn := not_or.mp (mt mem_union.mpr (mem_sdiff.mp hu).2)
      have hu' := not_or.mp (mt mem_union.mpr hn.1)
      exact hits_iff.mpr ⟨present hf.width hf.sound hf.models hf.frozen hf.pinned
        hv hu'.1 hn.2 (far hu'.2),mem_insert_self ..⟩
    · intro u hu t₀ ht he
      have hn := not_or.mp (mt mem_union.mpr (mem_sdiff.mp hu).2)
      have hu' := not_or.mp (mt mem_union.mpr hn.1)
      have hmem : pos i u ∈ clause i v t₀ := he ▸
        (show pos i u ∈ clause i v u by simp [clause])
      simpa [clause,(far hu'.2).1.symm] using hmem
  have hcard := card_sdiff_add_card_eq_card (subset_univ E)
  rw [card_univ,Fintype.card_fin] at hcard
  have he : E.card ≤ (exceptions Y I W i).card + d +
      (opponents Y W g A i v).card :=
    (card_union_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans
      (Nat.add_le_add_left (hy _) _)) _)
  omega

theorem total {E : Finset (Fin h)} (hp : 0 ≤ R)
    (hf : ∀ v ∉ E, (h:ℝ) ≤ (degree (G ∩ input m Y) (pos i v):ℝ) + R) :
    (h:ℝ)^2 ≤ load Y G i + h*((E.card:ℝ) + R) := by
  let f := fun v => (degree (G ∩ input m Y) (pos i v):ℝ)
  let S := univ \ E
  have hc : (S.card:ℝ) + E.card = h := by
    have hh := card_sdiff_add_card_eq_card (subset_univ E)
    rw [card_univ,Fintype.card_fin] at hh
    exact_mod_cast hh
  have h1 : ∑ _v ∈ S, (h:ℝ) ≤ ∑ v ∈ S, (f v + R) :=
    sum_le_sum fun v hv => hf v (mem_sdiff.mp hv).2
  rw [sum_add_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at h1
  have h2 : ∑ v ∈ S, f v ≤ load Y G i := by
    rw [load,Nat.cast_sum]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.cast_nonneg _)
  have h3 : (S.card:ℝ)*R ≤ h*R := mul_le_mul_of_nonneg_right
    (by linarith only [hc,Nat.cast_nonneg (α := ℝ) E.card]) hp
  linarith only [h1,h2,h3,congrArg (· * (h:ℝ)) hc]

end
end Flagship.Binary.Lift
