import WalkZero

/-!
# Centers with blocks of increasing sizes
-/
namespace Flagship.Containers.Routing.Half.Walk
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V Ω : Type*} [DecidableEq V] {H A G : Graph V} {W X E S : Finset V} {v : V}
variable {q p x y t a b c d h β : ℝ} {m k n r : ℕ} {w u z : V → ℝ}


namespace Gates
variable {j : ℕ} {i : Fin n} {u : Fin k} {S : Finset (Fin n)}

abbrev Site (n k : ℕ) := Fin n × Option ((u : Fin k) × Fin ((u.val+1)*n))
def center (k : ℕ) (i : Fin n) : Site n k := (i,none)
def leaf (i : Fin n) (u : Fin k) (z : Fin ((u.val+1)*n)) : Site n k := (i,some ⟨u,z⟩)
def block (i : Fin n) (u : Fin k) := univ.image (leaf i u)
def edge (S : Finset (Fin n)) (f : Fin n → Fin k) : Finset (Site n k) :=
  (univ \ S).image (center k) ∪ S.biUnion fun i => block i (f i)

def family (n k : ℕ) : Graph (Site n k) :=
  univ.filter fun E => ∃ S : Finset (Fin n), ∃ f : Fin n → Fin k,
    (∑ i ∈ S, ((f i).val+1)) ≤ k ∧ edge S f = E

theorem member {E : Finset (Site n k)} :
    E ∈ family n k ↔ ∃ S : Finset (Fin n), ∃ f : Fin n → Fin k,
    (∑ i ∈ S, ((f i).val+1)) ≤ k ∧ edge S f = E := by
  simp only [family,mem_filter,mem_univ,true_and]

theorem block_size (i : Fin n) (u : Fin k) : (block i u).card = (u.val+1)*n := by
  have hi : Injective (leaf i u) := by intro x y h;simpa [leaf] using h
  rw [block,card_image_of_injective _ hi,card_univ,Fintype.card_fin]

theorem centers (hi : i ∉ S) (f : Fin n → Fin k) : center k i ∈ edge S f :=
  mem_union_left _ (mem_image_of_mem _ (mem_sdiff.mpr ⟨mem_univ _,hi⟩))

theorem includes (hi : i ∈ S) (f : Fin n → Fin k) : block i (f i) ⊆ edge S f := by
  intro v hv
  exact mem_union_right _ (mem_biUnion.mpr ⟨i,hi,hv⟩)

theorem has_center {T : Finset (Fin n)} (ht : k < T.card) {E : Finset (Site n k)}
    (he : E ∈ family n k) : ∃ i ∈ T, center k i ∈ E := by
  obtain ⟨S,f,hf,rfl⟩ := member.mp he
  have hs : S.card ≤ k := le_trans (by simpa using (sum_le_sum (s:=S) (f:=fun _ => 1)
    (g:=fun i => (f i).val+1) (fun _ _ => Nat.succ_le_succ (Nat.zero_le _)))) hf
  obtain ⟨i,hi,hj⟩ := not_subset.mp (fun h : T ⊆ S => ht.not_ge ((card_le_card h).trans hs))
  exact ⟨i,hi,centers hj f⟩

theorem rank (hn : k < n) (hr : (k+1)*n ≤ r) : ranked (family n k) univ r := by
  intro E he
  obtain ⟨i,-,hi⟩ := has_center (T:=univ) (by simpa using hn) he
  refine ⟨⟨_,hi⟩,subset_univ _,?_⟩
  obtain ⟨S,f,hs,rfl⟩ := member.mp he
  refine (card_union_le _ _).trans ?_
  have h₁ : ((univ \ S).image (center k)).card ≤ n :=
    card_image_le.trans (card_le_univ _ |>.trans (Fintype.card_fin _).le)
  have h₂ : (S.biUnion fun i => block i (f i)).card ≤ k*n :=
    card_biUnion_le.trans (by simpa [block_size,sum_mul] using Nat.mul_le_mul_right n hs)
  exact (add_le_add h₁ h₂).trans (by rw [Nat.add_comm,←Nat.succ_mul];exact hr)

end Gates

end
end Flagship.Containers.Routing.Half.Walk
