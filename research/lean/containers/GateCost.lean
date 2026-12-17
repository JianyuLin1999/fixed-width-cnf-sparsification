import GateSignal

/-!
# Conditional mean price of the rejected children
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}
variable {m i j : ℕ} {X D Z : Finset V} {u : ℝ}

variable {L : ℕ → Finset V} {D : Finset ℕ} {σ : Finset ℕ → Prop} {o : ℕ → ℕ}
  {Q : ℕ → Finset V → Prop} {P : Finset V → Prop} {T : Finset V}
  {w : ℕ → ℝ} {J : ℕ → Finset V → Finset V} {F : Finset V → Finset V}

theorem toggle_cost (hi : i ∈ D) (hd : (D : Set ℕ).PairwiseDisjoint L)
    (hq : ∀ i ∈ D, Off (L i) (Q i))
    (hj : Designates (Q i) (L i) F)
    (hpr : law W a (blockPrice (Q i) b) = law W a (amount F))
    (σ : Finset ℕ → Prop) (o : ℕ → ℕ) :
    law W a (fun X => if i ∈ rejected σ o (flags D Q X) then amount F X else 0) =
      law W a (fun X => if i ∈ rejected σ o (flags D Q X) then b else 0) := by
  have hl : (fun X => if i ∈ rejected σ o (flags D Q X) then amount F X else 0) =
      fun X => testFn (toggleReject D σ Q o i) X * amount F X := by
    funext X
    by_cases hp : Q i X
    · simp [amount,(hj.exactness X).mpr hp]
    by_cases ht : toggleReject D σ Q o i X <;> simp [toggle_eq hi,hp,ht,testFn]
  have hr : (fun X => if i ∈ rejected σ o (flags D Q X) then b else 0) =
      fun X => testFn (toggleReject D σ Q o i) X * blockPrice (Q i) b X := by
    funext X
    by_cases hp : Q i X <;> by_cases ht : toggleReject D σ Q o i X <;>
      simp [toggle_eq hi,hp,ht,testFn,blockPrice]
  have hh := toggle_only hq i σ o
  rw [hl,hr,separate (split_arms hd hi) hh hj.localize.count,
    separate (split_arms hd hi) hh (blockPrice.only (hq i hi) _),hpr]

theorem gate_cost (ha : 0 ≤ a) (hd : (D : Set ℕ).PairwiseDisjoint L)
    (hq : ∀ i ∈ D, Off (L i) (Q i))
    (hJ : ∀ i ∈ D, Designates (Q i) (L i) (J i))
    (hw : ∀ i ∈ D, law W a (blockPrice (Q i) (w i)) = law W a (amount (J i)))
    (σ : Finset ℕ → Prop) (o : ℕ → ℕ) :
    law W a (amount (cascade D σ Q o J)) ≤
      law W a (fun X => ∑ i ∈ rejected σ o (flags D Q X), w i) := by
  have he (X : Finset V) :
      D.filter (fun i => i ∈ rejected σ o (flags D Q X)) = rejected σ o (flags D Q X) :=
    by
      rw [filter_mem_eq_inter]
      exact inter_eq_right.mpr ((filter_subset _ _).trans (flag_subset _ _ _))
  calc
    _ ≤ law W a (fun X =>
        ∑ i ∈ D, if i ∈ rejected σ o (flags D Q X) then amount (J i) X else 0) := by
      refine law_mono ha fun X _ => ?_
      rw [←sum_filter,he,amount,cascade]
      simpa only [Nat.cast_sum,amount] using
        (Nat.cast_le (α:=ℝ)).mpr
          (card_biUnion_le (s:=rejected σ o (flags D Q X)) (t:=fun i => J i X))
    _ = law W a (fun X =>
        ∑ i ∈ D, if i ∈ rejected σ o (flags D Q X) then w i else 0) := by
      rw [law_sum D (fun i X => if i ∈ rejected σ o (flags D Q X) then amount (J i) X else 0),
        law_sum D (fun i X => if i ∈ rejected σ o (flags D Q X) then w i else 0)]
      exact sum_congr rfl fun i hi => toggle_cost hi hd hq (hJ _ hi) (hw _ hi) σ o
    _ = _ := law_congr (fun X _ => by rw [←sum_filter,he]) a


end
end Flagship.Containers.Routing
