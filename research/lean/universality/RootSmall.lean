import RootUnions

/-!
# Uniformity over small sets of roots and forbidden vertices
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

theorem typical.dense {P : Finset (Fin n) → Finset (Fin n) → Host n → Prop}
    (hn : 2 ≤ n) (hp : 0 ≤ p) (hu : p ≤ 1)
    (hω : ((1+2*(M:ℝ)+(d+2))*Real.log n) ≤ ω^4)
    (h : ∀ U S, U.Nonempty → S.card ≤ M*U.card →
      coin (pairs n) p (fun G => mark (¬ P U S G)) ≤ Real.exp (-(ω^4 * U.card))) :
    typical n p d (fun G => ∀ U S, U.Nonempty → S.card ≤ M*U.card → P U S G) := by
  have hn' : 0 < n := by omega
  let Z := fun t => boundedSets (univ : Finset (Fin n)) (M*t)
  have hh : typical n p d (fun G => ∀ t ∈ range (n+1),
      ∀ U ∈ layer n t, ∀ S ∈ Z t, U.Nonempty → P U S G) := by
    have hr : (range (n+1)).card ≤ n^2 := by rw [card_range];nlinarith
    refine typical.all hn' hp hu hr ?_
    intro t _
    have ht : (layer n t).card ≤ n^t := by
      rw [layer,card_powersetCard,card_univ,Fintype.card_fin];exact Nat.choose_le_pow ..
    refine typical.all hn' hp hu ht ?_
    intro U hU
    have hz : (Z t).card ≤ n^(M*t+1*(M*t)) := bounded_card hn (i:=1) (by simp) _
    refine typical.all hn' hp hu hz ?_
    intro S hS
    by_cases h₀ : U.Nonempty
    swap
    · exact typical.trivial fun _ h => (h₀ h).elim
    have he := (mem_powersetCard.mp hU).2
    have hs : S.card ≤ M*U.card := he.symm ▸ (mem_filter.mp hS).2
    have ht' : 1 ≤ t := he ▸ card_pos.mpr h₀
    unfold typical
    simp only [h₀,true_implies]
    refine (h U S h₀ hs).trans ?_
    rw [he,one_div,←Real.exp_log (by positivity : 0 < (n:ℝ)^(_+(_+_):ℕ)),←Real.exp_neg,
      Real.exp_le_exp,neg_le_neg_iff,Real.log_pow]
    have hs' : 1 ≤ (t:ℝ) := by exact_mod_cast ht'
    have hl := Real.log_nonneg (by exact_mod_cast hn' : 1 ≤ (n:ℝ))
    have hm := mul_le_mul_of_nonneg_right hω (Nat.cast_nonneg t : (0:ℝ) ≤ t)
    have hl' := mul_le_mul_of_nonneg_left hs'
      (show (0:ℝ) ≤ ((d:ℝ)+2)*Real.log n by positivity)
    push_cast
    linarith
  refine hh.weaken hp hu fun G he U S hU hS =>
    he U.card (mem_range.mpr ?_) U (mem_powersetCard.mpr ⟨subset_univ _,rfl⟩) S
      (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),hS⟩) hU
  have hx : U.card ≤ n := by simpa using card_le_card (subset_univ U)
  omega

theorem typical.area {P : Finset (Fin n) → Host n → Fin n → Host n → Prop}
    (hn : 2 ≤ n) (hp : 0 ≤ p) (hu : p ≤ 1) (K : ℕ)
    (h : ∀ W C o, W.card ≤ K → C.card ≤ K → C ⊆ pairs n →
      typical n p (1+(K+2*K+(K+1*K+d))) (P W C o)) :
    typical n p d (fun G => ∀ W C o, W.card ≤ K → C.card ≤ K → C ⊆ pairs n → P W C o G) := by
  have hn' : 0 < n := by omega
  let Z := boundedSets (univ : Finset (Fin n)) K
  let Y := boundedSets (pairs n) K
  have hh : typical n p d (fun G => ∀ W ∈ Z, ∀ C ∈ Y, ∀ o, P W C o G) := by
    refine typical.all hn' hp hu (bounded_card hn (i:=1) (by simp) K) ?_
    intro W hw
    refine typical.all hn' hp hu (bounded_card hn (pair_count n) K) ?_
    intro C hc
    refine typical.points hn' hp hu fun o =>
      h W C o (mem_filter.mp hw).2 (mem_filter.mp hc).2 (mem_powerset.mp (mem_filter.mp hc).1)
  exact hh.weaken hp hu fun _ h W C o hw hc hs => h W
    (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),hw⟩)
    C (mem_filter.mpr ⟨mem_powerset.mpr hs,hc⟩) o

end
end Flagship.Containers.Routing.Universality.Pivot
