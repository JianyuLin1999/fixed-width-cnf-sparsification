import SpectrumThree

/-!
# Free sets of graph states below price three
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

structure States (H : Graph V) (W : Finset V) (w : V → ℝ) (T : ℝ)
    (f : Fin n → Finset V) : Prop where
  pos : ∀ v, 0 < w v
  rank : ranked H W 2
  budget : Costly H w T
  inj : Injective f
  opt : ∀ i, Pure H W w T (f i)
  small : T < 3

def free (f : Fin n → Finset V) (i : Fin n) := active f \ f i

def mass (w : V → ℝ) (S : Finset V) := ∑ v ∈ S, w v

def piece (f : Fin n → Finset V) (i j : Fin n) :=
  if i = j then ∅ else free f i ∩ free f j

def share (w : V → ℝ) (f : Fin n → Finset V) (i j : Fin n) := mass w (piece f i j)

variable {f : Fin n → Finset V} {i j k l a b : Fin n}

theorem States.free_size (h : States H W w T f) (i : Fin n) :
    mass w (free f i) = mass w (active f) - T := by
  rw [eq_sub_iff_add_eq,←(h.opt i).2.1]
  exact sum_sdiff (active_in f i)

theorem States.no_triple (h : States H W w T f) (hij : i ≠ j)
    (hik : i ≠ k) (hjk : j ≠ k)
    (hi : v₀ ∈ free f i) (hj : v₀ ∈ free f j) (hk : v₀ ∈ free f k) : False := by
  obtain ⟨h₀,hi⟩ := mem_sdiff.mp hi
  obtain ⟨l,_,hl⟩ := mem_biUnion.mp h₀
  let S := f i ∩ f j ∩ f k
  have hs : 1 ≤ ∑ v ∈ S, w v := by
    refine graph_link h.pos h.rank h.budget (h.opt l) hl (h.opt i) hi ?_
    intro u _ _ hu
    exact mem_inter.mpr ⟨mem_inter.mpr ⟨hu _ (h.opt i) hi,
      hu _ (h.opt j) (mem_sdiff.mp hj).2⟩,hu _ (h.opt k) (mem_sdiff.mp hk).2⟩
  have h₁ := three h.pos h.rank h.budget (h.opt i) (h.opt j) (h.opt k)
    (h.inj.ne hij) (h.inj.ne hik) (h.inj.ne hjk) (S:=S)
    (inter_subset_left.trans inter_subset_left)
    (inter_subset_left.trans inter_subset_right) inter_subset_right
  linarith [h.small]

theorem piece_in (f : Fin n → Finset V) (i j : Fin n) : piece f i j ⊆ free f i := by
  unfold piece; split; exact empty_subset _; exact inter_subset_left

theorem States.separate (h : States H W w T f) (i : Fin n) (hjk : j ≠ k) :
    Disjoint (piece f i j) (piece f i k) := by
  by_cases hij : i = j
  · simp [piece,hij]
  by_cases hik : i = k
  · simp [piece,hik]
  rw [piece,piece,if_neg hij,if_neg hik,disjoint_left]
  exact fun _ hx hy => h.no_triple hij hik hjk (mem_inter.mp hx).1
    (mem_inter.mp hx).2 (mem_inter.mp hy).2

end
end Flagship.Containers.Routing.Precision.Spectrum
