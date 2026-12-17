import ReuseBlocks

/-!
# A regular directed presentation with one extra slot per variable
-/
namespace Flagship.Containers.Routing.Reused.Hierarchy
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V R : Type*} [DecidableEq V] [DecidableEq R]
variable {P Q : Finset V → Prop} {W U X Y Z S E F T I J D : Finset V} {H A G B : Graph V}
variable {q p x y z t a b c d e h w δ : ℝ} {m k n i l r j : ℕ}
variable {C : Finset V} {N : Graph R} {π : V → R} {v u : V} {d : ℕ}

variable {g : R → Fin d → R} {u₀ v₀ : R} {c₀ : Fin (d+1)} {Z₀ : Finset (Occ R k m d)}

abbrev branch (g : R → Fin d → R) (u : R) (X : Finset (Occ R k m d)) :=
  dark u 0 X ∨ ∀ i, dark (g u i) i.succ X

def support (g : R → Fin d → R) (k m : ℕ) (u : R) : Finset (Occ R k m d) :=
  leaves k m u 0 ∪ univ.biUnion (fun i => leaves k m (g u i) i.succ)

abbrev accepts (g : R → Fin d → R) (X : Finset (Occ R k m d)) := ∀ u, branch g u X

theorem fan (g : R → Fin d → R) (hd : 0 < d) (hk : 0 < k) (hm : 0 < m) (u : R) :
    ReadTree (branch g u) (support g k m u) (2*k) := by
  have hn : (univ : Finset (Fin d)).Nonempty := ⟨⟨0,hd⟩,mem_univ _⟩
  have hh := (collect hn (fun i => rows (g u i) i.succ hk hm)
    (fun i j hij => separate (fun he => hij
      (Fin.succ_injective _ (congrArg Prod.snd he))) k m)).1
  have hs : Disjoint (leaves k m u (0:Fin (d+1)))
      (univ.biUnion (fun i => leaves k m (g u i) i.succ)) :=
    (disjoint_biUnion_right _ _ _).mpr fun i _ =>
      separate (fun he => i.succ_ne_zero (congrArg Prod.snd he).symm) k m
  simpa [branch,support,two_mul] using ReadTree.any (rows u 0 hk hm) hh hs

theorem disjoint_fan (h : ∀ i, Injective (fun u => g u i))
    (hu : u₀ ≠ v₀) (k m : ℕ) :
    Disjoint (support g k m u₀) (support g k m v₀) := by
  rw [support,support,disjoint_union_left,disjoint_union_right,disjoint_union_right]
  refine ⟨⟨separate (fun he => hu (congrArg Prod.fst he)) k m,?_⟩,⟨?_,?_⟩⟩
  · exact (disjoint_biUnion_right _ _ _).mpr fun i _ =>
      separate (fun he => i.succ_ne_zero (congrArg Prod.snd he).symm) k m
  · exact (disjoint_biUnion_left _ _ _).mpr fun i _ =>
      separate (fun he => i.succ_ne_zero (congrArg Prod.snd he)) k m
  refine (disjoint_biUnion_left _ _ _).mpr fun i _ =>
    (disjoint_biUnion_right _ _ _).mpr fun j _ => separate ?_ k m
  intro he
  have hij := Fin.succ_injective _ (congrArg Prod.snd he)
  subst j
  exact hu (h i (congrArg Prod.fst he))

variable [Fintype R]

theorem whole [Nonempty R] (h : ∀ i, Injective (fun u => g u i))
    (hd : 0 < d) (hk : 0 < k) (hm : 0 < m) :
    ReadTree (accepts g) (univ.biUnion (support g k m)) (2*k) := by
  have hh := (collect (univ_nonempty (α:=R)) (fan g hd hk hm)
    (fun _ _ huv => disjoint_fan h huv k m)).1
  simpa [accepts] using hh

def edge (g : R → Fin d → R) (z : R × Fin d) : Finset R := {z.1,g z.1 z.2}

def arcs (g : R → Fin d → R) : Graph R := univ.image (edge g)

theorem arc_in (g : R → Fin d → R) (x : R) (i : Fin d) :
    ({x,g x i} : Finset R) ∈ arcs g := mem_image_of_mem (edge g) (mem_univ (x,i))

theorem arc_two (hf : ∀ u i, u ≠ g u i) : PairsOnly (arcs g) := by
  intro E he
  obtain ⟨⟨x,i⟩,_,rfl⟩ := mem_image.mp he
  exact ⟨x,g x i,hf x i,rfl⟩

theorem arc_count (hi : Injective (edge g)) : (arcs g).card = Fintype.card R*d := by
  rw [arcs,card_image_of_injective _ hi]
  simp

end
end Flagship.Containers.Routing.Reused.Hierarchy
