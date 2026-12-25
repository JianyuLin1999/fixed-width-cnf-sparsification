import SpectrumProduct

/-!
# A rank-r system with r+1 optimal covers below the second integer
-/
namespace Flagship.Containers.Routing.Precision.Spectrum
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v} [DecidableEq I]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {i j k d m n h r : ℕ}

def tooth (i : Fin r) :=
  insert (false,i) ((univ.erase i).map (Embedding.sectR true (Fin r)))

def teeth (r : ℕ) := (univ : Finset (Fin r)).image tooth

def tariff (q : ℝ) (a : Bool × Fin r) := if a.1 then 1 else q

variable {i j : Fin r} {F D : Finset (Bool × Fin r)}

theorem in_tooth (b : Bool) (j i : Fin r) :
    (b,j) ∈ tooth i ↔ (b = false ∧ j = i) ∨ (b = true ∧ j ≠ i) := by
  have he (j : Fin r) : Embedding.sectR true (Fin r) j = (true,j) := rfl
  cases b <;> simp [tooth,he]

theorem teeth_rank (r : ℕ) : ranked (teeth r) univ r := by
  intro E he
  obtain ⟨i,_,rfl⟩ := mem_image.mp he
  refine ⟨⟨_,mem_insert_self _ _⟩,subset_univ _,?_⟩
  refine (card_insert_le _ _).trans ?_
  rw [card_map,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
  have := i.isLt
  omega

theorem tariff_pos (hq : 0 < q) (v : Bool × Fin r) : 0 < tariff q v := by
  unfold tariff; split <;> positivity

variable {u : Bool × Fin r → ℝ}

theorem only_back (hs : F ⊆ tooth i) (h : (false,i) ∉ F) (hb : ∀ j, u (true,j) = 1) :
    ∏ v ∈ F, u v = 1 := by
  refine prod_eq_one fun v hv => ?_
  rcases v with ⟨b,j⟩
  rcases (in_tooth _ _ _).mp (hs hv) with ⟨rfl,rfl⟩|⟨rfl,_⟩
  · exact (h hv).elim
  exact hb _

theorem tooth_price (hs : F ⊆ tooth i) (hb : ∀ j, u (true,j) = 1)
    (hq : u (false,i) ≤ 1) : u (false,i) ≤ ∏ v ∈ F, u v := by
  by_cases h : (false,i) ∈ F
  · rw [←mul_prod_erase _ _ h,only_back (erase_subset _ _ |>.trans hs)
      (notMem_erase _ _) hb,mul_one]
  rwa [only_back hs h hb]

theorem leaf_total (hm : 1 ≤ m) :
    ((m+1:ℕ) : ℝ) * (1/(m:ℝ)) = 1/(m:ℝ) + 1 := by
  push_cast
  field_simp
  ring

end
end Flagship.Containers.Routing.Precision.Spectrum
