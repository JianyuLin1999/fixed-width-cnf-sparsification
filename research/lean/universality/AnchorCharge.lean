import AnchorFactor

/-!
# Remote and general charges for a single forbidden graph
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}

variable {C A B F G H : Host n} {S T E U W P : Finset (Fin n)} {v w' : Fin n} {J : Host m}
variable {f g : Fin n → Fin m}

open Sprinkle
variable {ω : ℝ}

variable {K L M c : ℕ} {X Y Z : Finset (Fin n)} {e e' : Fin n → Fin n}
variable {R Q : Finset (Fin n → Fin n)} {o v' r' t' : Fin n}

variable {ν : Fin n → Fin m} {ι : Fin m → Fin n} {u₀ : Fin m}
variable {Λ Γ : Finset (Host n)} {I : Finset (Ticket n m)}

structure FeasibleAnchor (H G : Host n) (X W : Finset (Fin n)) (e : Fin n → Fin n)
    (Δ m : ℕ) (ω p : ℝ) : Prop where
  start : Anchors H G X W e ω p
  count : (univ \ W).card = m
  large : n ≤ 2*m
  nonempty : 0 < n
  pos : 0 < p
  rise : 1 ≤ ω
  room : anchorMargin Δ ≤ ω
  input : H ⊆ pairs n
  degree : Deg H Δ
  density : Sufficient H ω p

theorem FeasibleAnchor.free (ha : FeasibleAnchor H G X W e Δ m ω p) : 0 < m := by
  have := ha.large
  have := ha.nonempty
  omega

theorem FeasibleAnchor.cost (ha : FeasibleAnchor H G X W e Δ m ω p)
    (hg : Disjoint C G) (hc : C ⊆ pairs n) (h₀ : C.Nonempty)
    (z : Fin n) (ν : Fin n → Fin m) (P : Ticket n m → Prop) :
    bill P (anchoredBlock z W e ν C H) ≤ payAt (p/ω^6) Δ C := by
  have he : ((sightings z W e C H).card:ℝ) ≤ capAt Δ W C ω p :=
    (ha.start.trace_count Subset.rfl ha.nonempty ha.pos ha.rise ha.input ha.degree ha.density
      hg hc (has_parts h₀) z).1
  refine (anchoredBill z W e ν C H P).trans (le_trans ?_
    (cap_rate ha.free ha.large ha.pos ha.rise ha.room hc h₀ W))
  apply mul_le_mul_of_nonneg_right _ (by unfold fee;positivity)
  refine (Nat.cast_le.mpr (card_filter_le ..)).trans (he.trans ?_)
  exact le_mul_of_one_le_left (capAt_nn ha.rise ha.pos ..) (by simp)

theorem FeasibleAnchor.remote_cost (ha : FeasibleAnchor H G X W e Δ m ω p)
    (hh : Coordinates W e ν ι) (hg : Disjoint C G) (hc : C ⊆ pairs n) (h₀ : C.Nonempty)
    (z : Fin n) (ht : remote W e C H (ι u₀)) :
    (n:ℝ)*bill (atRan u₀) (anchoredBlock z W e ν C H) ≤ payAt (p/ω^6) Δ C := by
  have he := ha.start.trace_range ha.nonempty ha.pos ha.rise ha.input ha.degree ha.density
    hg hc (has_parts h₀) z ht
  refine (mul_le_mul_of_nonneg_left (anchoredBill z W e ν C H (atRan u₀))
    (Nat.cast_nonneg n)).trans (le_trans ?_
      (cap_rate ha.free ha.large ha.pos ha.rise ha.room hc h₀ W))
  rw [←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by unfold fee;positivity)
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
    (card_le_card (hh.restrict z C H u₀))) (Nat.cast_nonneg n)).trans
    (he.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by norm_num))
      (capAt_nn ha.rise ha.pos ..)))

end
end Flagship.Containers.Routing.Universality.Pivot
