import BarrierCompare

/-!
# An explicit optimum and the tests on the first block
-/
namespace Flagship.Containers.Routing.RatioBound.Barrier
open Finset Function Fragments Sprinkle Expansion
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B L K : Graph V} {W X Y S E F U T P I C D : Finset V}
variable {q p x y t a δ b u c z M R d₀ w : ℝ} {m k n r i h s l j d : ℕ} {v : V}

theorem allow_level (hs : s < k) (W D : Finset V) :
    Allows (family W D k s) (W ∪ D) ∅ (W.powersetCard (s+1)) := by
  intro Y _ hl
  have hh := Nat.le_of_lt_succ (level_legal.mp hl)
  rw [empty_union]
  exact clear.mpr ⟨hh.trans_lt hs,Or.inl hh⟩

theorem level_ratio (hd : Disjoint W D) (s : ℕ) (p t : ℝ) :
    ratio (W.powersetCard (s+1)) (W ∪ D) t (p/4) = base W p t * bump W s p t := by
  rw [ratio,below_level hd,below_level hd,base_eq,bump]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

theorem optimum (g : Params W D k s p t) (hD : base D p t * 12^k ≤ 1) :
    ratio (W.powersetCard (s+1)) (W ∪ D) t (p/4) =
      score (family W D k s) (W ∪ D) t p ∅ := by
  have hs : s < k := by have := g.step;omega
  apply le_antisymm (lower (allow_level hs W D) _ _)
  obtain ⟨K,ha,hr⟩ := attained (family W D k s) (W ∪ D) ∅ t (p/4)
  rw [←hr,level_ratio g.sep]
  exact whole g hD ha

theorem floor (g : Params W D k s p t) (hD : base D p t * 12^k ≤ 1) :
    base W p t ≤ score (family W D k s) (W ∪ D) t p ∅ := by
  rw [←optimum g hD,level_ratio g.sep]
  exact le_mul_of_one_le_right (base_pos _ _ _).le (one_le_bump g)

theorem passes (g : Params W D k s p t) (hD : base D p t * 12^k ≤ 1)
    (hB : U ⊆ W) (hb : U.card ≤ s) :
    (1/4:ℝ)^U.card * score (family W D k s) (W ∪ D) t p ∅ ≤
      score (family W D k s) (W ∪ D) t p U := by
  have hs : s < k := by have := g.step;omega
  have he : Legal (family W D k s) ∅ := clear.mpr (by simp;omega)
  have hl : Legal (W.powersetCard (s+1)) U :=
    level_legal.mpr (by rw [inter_eq_left.mpr hB];omega)
  have hh := local_ratio g.hp g.ht g.top g.unit he (allow_level hs W D)
    (optimum g hD) (hB.trans subset_union_left) hl
  rw [empty_union] at hh
  exact hh

end
end Flagship.Containers.Routing.RatioBound.Barrier
