import SoftBudget

/-!
# Two terms of the worst fractional cost of the pointwise method
-/
namespace Flagship.Containers.Routing.Soft.Families
open Finset Function Fragments Shadow Pivotal Traces
open scoped Classical
noncomputable section
variable {V U : Type} [DecidableEq V] [DecidableEq U] {H A C G : Graph V}
variable {W X Y Z E F S T P R D : Finset V} {v : V}
variable {a b t x q u c y w δ : ℝ} {k n m d r l h i j s z : ℕ}

theorem lower (hq : 0 < q) (hu : q ≤ 1) (hd : 1/q ≤ tower d)
    (hh : Enough r q b) :
    mainTerm r - d - 12 ≤ b := by
  by_cases h : height r ≤ height (height r)+d+10
  · have h₁ : (height r:ℝ) ≤ height (height r)+d+10 := by exact_mod_cast h
    unfold mainTerm
    linarith [hh.1]
  let n := height r - height (height r) - d - 11
  have hn : n+height (height r)+d+11 = height r := by unfold n;omega
  have hk : n+height (n+1)+d+10 < height r := by
    have := mono_height (by omega : n+1 ≤ height r)
    omega
  obtain ⟨m,H,hm,ht,_,hp,hl,_,hw,_⟩ := separation hq hu hd n
  have hb : Based H univ :=
    fun E he => ⟨card_pos.mp (lt_of_lt_of_le (by decide) (ht.size E he)),subset_univ _⟩
  have hc : PairCap H := fun P he => hp P he.ge
  have hs := hh.test hq (show (univ : Finset (Fin m)).Nonempty from
    ⟨⟨0,hm⟩,mem_univ _⟩) hb hc (fun E he => (hl E he).trans (high_iff.mp hk).le) hw
  have heq : (n:ℝ)+height (height r)+d+11 = height r := by exact_mod_cast hn
  rw [Nat.cast_succ] at hs
  unfold mainTerm
  linarith

theorem order (r : ℕ) (hq : 0 < q) (hu : 96*q ≤ 1) (hd : 1/q ≤ tower d) :
    mainTerm r - d - 12 ≤ worst r q ∧ worst r q ≤ mainTerm r + 39 := by
  have he := upper r hq hu
  have hn : {b | Enough r q b}.Nonempty := ⟨_,he⟩
  refine ⟨le_csInf hn (fun _ h => lower hq (by linarith) hd h),?_⟩
  exact csInf_le (show BddBelow {b | Enough r q b} from ⟨0,fun _ h => h.1⟩) he

/-- A version with no hypothesis on the height of the reciprocal price. -/
theorem sharp (r : ℕ) (hq : 0 < q) (hu : 96*q ≤ 1) :
    (height r:ℝ) - height (height r) - height ⌈1/q⌉₊ - 12 ≤ worst r q ∧
    worst r q ≤ (height r:ℝ) - height (height r) + 39 :=
  order r hq hu ((Nat.le_ceil _).trans (Nat.cast_le.mpr (tower_height _)))

end
end Flagship.Containers.Routing.Soft.Families
