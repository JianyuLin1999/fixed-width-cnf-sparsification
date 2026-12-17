import TwinCopy

/-!
# The fan test and the two-copy shield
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

namespace Hit

open OrderLaw
variable {R Q : Finset (Host n)}

namespace Twins
variable {π : Equiv.Perm (Fin n)}

def shy (Δ : ℕ) (U S : Finset (Fin n)) (G : Host n) :=
  ∀ v ∈ S, ∀ F ∈ powersetCard Δ (univ \ U), ¬complete (insert v F) ⊆ G

def test (Δ : ℕ) (U S : Finset (Fin n)) (G : Host n) := mark (shy Δ U S G)

theorem test_eq (Δ : ℕ) (U S : Finset (Fin n)) (G : Host n) :
    test Δ U S G = shield complete (S.biUnion (fan Δ U)) G := by
  simp [test,shy,shield,mem_biUnion,fan,forall_exists_index]
  congr 1
  exact propext ⟨fun h _ x hx Y hY hc he => he ▸ h x hx Y hY hc,
    fun h x hx Y hY hc => h _ x hx Y hY hc rfl⟩

theorem tests (S T : Finset (Fin n)) (Δ : ℕ) (G : Host n) :
    test Δ (S ∪ T) S G * test Δ (S ∪ T) T G =
      shield complete (fans Δ (S ∪ T)) G := by
  have h : shy Δ (S ∪ T) (S ∪ T) G ↔ shy Δ (S ∪ T) S G ∧ shy Δ (S ∪ T) T G :=
    by simp only [shy,Finset.forall_mem_union]
  unfold fans
  rw [←test_eq]
  unfold test
  simp only [h,mark]
  split_ifs <;> simp_all

theorem test_le (S T : Finset (Fin n)) (Δ : ℕ) (G : Host n) :
    mark (S ⊆ unhit Δ G) ≤ test Δ (S ∪ T) S G := by
  rw [←shield_set,test_eq]
  have hx : S.biUnion (fan Δ (S ∪ T)) ⊆ touches Δ S := by
    intro E he
    obtain ⟨v,hv,hf⟩ := mem_biUnion.mp he
    exact mem_biUnion.mpr ⟨v,hv,(fan_data (mem_union_left T hv) hf).1⟩
  unfold shield mark
  split_ifs <;> norm_num
  exact False.elim (by grind)

theorem test_blind (hd : Disjoint S T) (Δ : ℕ) :
    blind (block S) (test Δ (S ∪ T) T) := by
  intro G
  apply congrArg mark
  apply propext
  constructor
  · intro h v hv F hf he
    refine h v hv F hf (fun E hE => mem_sdiff.mpr ⟨he hE,?_⟩)
    intro hb
    apply (mem_filter.mp hb).2
    intro Z hz hs
    have hh : ∀ x ∈ E, x ∉ S := by
      intro x hx hxs
      rcases mem_insert.mp ((mem_powersetCard.mp hE).1 hx) with rfl|hx'
      · exact disjoint_left.mp hd hxs hv
      exact (mem_sdiff.mp ((mem_powersetCard.mp hf).1 hx')).2 (mem_union_left T hxs)
    exact fun x hx => False.elim (hh x (hz hx) (hs hx))
  exact fun h v hv F hf he => h v hv F hf (he.trans sdiff_subset)

end Twins

end Hit

end
end Flagship.Containers.Routing.Universality.Pivot
