import RootFilter
import PivotProportion

/-!
# Union bounds with a prescribed power of the order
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

def typical (n : ℕ) (p : ℝ) (d : ℕ) (P : Host n → Prop) :=
  coin (pairs n) p (fun G => mark (¬P G)) ≤ 1/(n:ℝ)^d

variable {P₁ P₂ : Host n → Prop}

theorem typical.weaken (h : typical n p d P₁) (hp : 0 ≤ p) (hu : p ≤ 1)
    (hf : ∀ G, P₁ G → P₂ G) : typical n p d P₂ :=
  (coin_mono hp hu (fun G _ => mark_order (mt (hf G)))).trans h

theorem typical.both (h₁ : typical n p (d+1) P₁) (h₂ : typical n p (d+1) P₂)
    (hn : 2 ≤ n) (hp : 0 ≤ p) (hu : p ≤ 1) :
    typical n p d (fun G => P₁ G ∧ P₂ G) := by
  have he (G : Host n) : mark (¬ (P₁ G ∧ P₂ G)) ≤ mark (¬P₁ G) + mark (¬P₂ G) := by
    by_cases h : P₁ G <;> by_cases h' : P₂ G <;> simp [h,h']
  have h := coin_mono hp hu (W:=pairs n) (fun G _ => he G)
  rw [coin_plus] at h
  refine h.trans ((add_le_add h₁ h₂).trans ?_)
  have hn' : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have : 0 < (n:ℝ) := by linarith
  rw [pow_succ]; field_simp;linarith

theorem typical.all {ι : Type*} {P : ι → Host n → Prop} (hn : 0 < n)
    (hp : 0 ≤ p) (hu : p ≤ 1) {S : Finset ι} (hs : S.card ≤ n^k)
    (h : ∀ i ∈ S, typical n p (k+d) (P i)) :
    typical n p d (fun G => ∀ i ∈ S, P i G) := by
  have he := coin_mono hp hu (W:=pairs n)
    (fun G _ => mark_join S (fun i => P i G))
  rw [coin_sum S _ _ (fun i G => mark (¬ P i G))] at he
  refine he.trans ((sum_le_sum h).trans ?_)
  rw [sum_const,nsmul_eq_mul,pow_add]
  have hh : (S.card:ℝ) ≤ (n:ℝ)^k := by exact_mod_cast hs
  field_simp
  exact hh

theorem typical.points {P : Fin n → Host n → Prop} (hn : 0 < n)
    (hp : 0 ≤ p) (hu : p ≤ 1) (h : ∀ i, typical n p (1+d) (P i)) :
    typical n p d (fun G => ∀ i, P i G) := by
  simpa only [mem_univ,true_implies] using
    typical.all (P:=P) hn hp hu (S:=univ) (k:=1) (d:=d) (by simp) (fun i _ => h i)

theorem typical.trivial (hf : ∀ G, P₁ G) :
    typical n p d P₁ := by
  unfold typical
  simp only [hf,not_true_eq_false,mark_false (by simp : ¬False),coin_fixed]
  positivity

variable {V : Type*} [DecidableEq V]

def boundedSets (S : Finset V) (k : ℕ) := S.powerset.filter fun T => T.card ≤ k

theorem bounded_card (hn : 2 ≤ n) {S : Finset V} (hs : S.card ≤ n^i) (k : ℕ) :
    (boundedSets S k).card ≤ n^(k+i*k) := by
  let L := fun j => powersetCard j S
  have h : boundedSets S k ⊆ (range (k+1)).biUnion L := by
    intro T ht
    obtain ⟨ht,hu⟩ := mem_filter.mp ht
    exact mem_biUnion.mpr ⟨T.card,mem_range.mpr (by omega),
      mem_powersetCard.mpr ⟨mem_powerset.mp ht,rfl⟩⟩
  have hu (j) (hj : j ∈ range (k+1)) : (L j).card ≤ n^(i*k) := by
    rw [show (L j).card = _ from card_powersetCard j S]
    refine (Nat.choose_le_pow _ _).trans ((Nat.pow_le_pow_left hs _).trans ?_)
    rw [←pow_mul]
    exact Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ (Nat.le_of_lt_succ (mem_range.mp hj)))
  refine (card_le_card h).trans (card_biUnion_le.trans ((sum_le_sum hu).trans ?_))
  rw [sum_const,smul_eq_mul,card_range,pow_add]
  exact Nat.mul_le_mul_right _ (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hn _))

end
end Flagship.Containers.Routing.Universality.Pivot
