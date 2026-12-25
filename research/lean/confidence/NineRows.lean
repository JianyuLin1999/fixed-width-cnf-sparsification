import NineRemove

/-!
# Profiles of omissions and directed unit charges
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Nine
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v} [DecidableEq I]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {i j k d m n h r : ℕ}


variable {f : Fin 9 → Finset V} {P Q R₀ : Finset (Fin 9)} {i₀ j₀ : Fin 9}
abbrev Set9 := Finset (Fin 9)

def row (f : Fin 9 → Finset V) (v : V) : Set9 := univ.filter fun i => v ∉ f i

@[simp] theorem mem_row : i₀ ∈ row f v₀ ↔ v₀ ∉ f i₀ := by simp [row]

def Occurs (f : Fin 9 → Finset V) (P : Set9) : Prop :=
  ∃ v ∈ active f, row f v = P

def common (f : Fin 9 → Finset V) (P : Set9) : Finset V :=
  (active f).filter fun v => Disjoint P (row f v)

def charge (f : Fin 9 → Finset V) (P : Set9) (i : Fin 9) :=
  (common f P).filter fun v => i ∈ row f v

theorem row_move (e : Equiv.Perm (Fin 9)) (v : V) :
    row (f ∘ e) v = (row f v).image e.symm := by
  ext i
  rw [mem_image]
  constructor
  · exact fun h => ⟨e i,by simpa using h,e.symm_apply_apply _⟩
  rintro ⟨u,hu,rfl⟩
  simpa using hu

theorem occurs_move (e : Equiv.Perm (Fin 9)) (P : Set9) :
    Occurs (f ∘ e) P ↔ Occurs f (P.image e) := by
  have ha : active (f ∘ e) = active f := by
    ext v
    simp only [active,mem_biUnion,mem_univ,true_and,comp_apply]
    constructor
    · rintro ⟨a,ha⟩
      exact ⟨e a,ha⟩
    rintro ⟨a,ha⟩
    exact ⟨e.symm a,by simpa using ha⟩
  simp only [Occurs,ha]
  refine exists_congr (fun v => and_congr_right (fun _ => ?_))
  rw [row_move]
  constructor
  · intro h
    rw [←h,image_image];simp
  intro h
  rw [h,image_image];simp

theorem common_in (hi : i₀ ∈ P) : common f P ⊆ f i₀ := by
  intro v hv
  by_contra hh
  exact disjoint_left.mp (mem_filter.mp hv).2 hi (mem_row.mpr hh)

theorem common_one (f : Fin 9 → Finset V) (i : Fin 9) : common f {i} = f i := by
  refine Subset.antisymm (common_in (mem_singleton_self _)) ?_
  intro v hv
  exact mem_filter.mpr ⟨active_in f i hv,disjoint_singleton_left.mpr (by simp [hv])⟩

theorem System.unit (h : System H W w T f) (ha : Occurs f P)
    (hp : P.Nonempty) (hi : i₀ ∉ P) : 1 ≤ mass w (charge f P i₀) := by
  obtain ⟨v,_,rfl⟩ := ha
  obtain ⟨j,hj⟩ := hp
  refine graph_link h.pos h.rank h.budget (h.opt i₀) (v₀:=v) (by simpa using hi)
    (h.opt j) (mem_row.mp hj) ?_
  intro u _ hu hz
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨active_in f j (hz _ (h.opt j) (mem_row.mp hj)),
    disjoint_left.mpr ?_⟩,mem_row.mpr hu⟩
  exact fun i hi hi' => mem_row.mp hi' (hz _ (h.opt i) (mem_row.mp hi))

end
end Flagship.Containers.Routing.Precision.Spectrum.Nine
