import FiberPower

/-!
# The probability of an arbitrary shared downset
-/
namespace Flagship.Containers.Routing.Fibers
open Finset Function Fragments Real
open Vertex
open Erasure (IdealOn Inside)
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v} {J : Finset I}
variable {H G K : Graph V} {W X Y Z U S F E B R A : Finset V} {i : V}
variable {f g h l : Finset V → ℝ} {a b c d p q P t s x y z w M T u₀ α β γ ρ ℓ δ η : ℝ}
variable {j k r m n : ℕ}

def gate (A B : Finset V) (m : ℕ) (K : Graph V) :=
  (book A B m).powerset.filter fun D => readB B D ∈ K

def safe (A B : Finset V) (m : ℕ) (H K : Graph V) :=
  (gate A B m K).filter (Legal (pile A m H))

theorem gate_ideal (hk : IdealOn B K) (A : Finset V) (m : ℕ) :
    IdealOn (book A B m) (gate A B m K) := by
  refine ⟨mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simpa [readB] using hk.empty⟩,fun _ h => mem_powerset.mp (mem_filter.mp h).1,?_⟩
  intro X Y hy hx
  obtain ⟨h,hk'⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨mem_powerset.mpr (hy.trans (mem_powerset.mp h)),
    hk.lower (read_mono hy B) hk'⟩

theorem safe_ideal (hk : IdealOn B K) (hr : ranked H (A ∪ B) r) (m : ℕ) :
    IdealOn (book A B m) (safe A B m H K) := by
  have hg := gate_ideal hk A m
  refine ⟨mem_filter.mpr ⟨hg.empty,?_⟩,fun _ h => hg.ground (mem_filter.mp h).1,?_⟩
  · exact fun E he hm => (pile_rank hr m _ he).1.ne_empty (subset_empty.mp hm)
  intro X Y hy hx
  obtain ⟨h,hl⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hg.lower hy h,hl.mono hy⟩

theorem on_book {D : Finset (V × ℕ)} (hy : Y ⊆ B) (hs : D ⊆ page A m) :
    Y.image (band 0) ∪ D ⊆ book A B m :=
  union_subset_union (image_mono _ hy) hs

theorem gate_mass (hd : Disjoint B A) (m : ℕ) (p y : ℝ) (K : Graph V) :
    Vertex.mass (book A B m) (rate A p y) (gate A B m K) = Vertex.mass B (Vertex.ray y) K := by
  rw [Vertex.mass,read_avg hd,Vertex.mass]
  refine Vertex.avg_congr (fun Y hy => ?_) _
  have he : Vertex.avg (page A m) (rate A p y) (fun _ => Erasure.mark K Y) =
      Erasure.mark K Y := Vertex.avg_const _ _ _
  refine Eq.trans ?_ he
  refine Vertex.avg_congr (fun D hs => ?_) _
  simp [Erasure.mark,gate,on_book hy hs,read_page hd hy hs]

theorem safe_mass (hd : Disjoint B A) (m : ℕ) (p y : ℝ) (H K : Graph V) :
    Vertex.mass (book A B m) (rate A p y) (safe A B m H K) =
      Vertex.avg B (Vertex.ray y) (fun Y => Erasure.mark K Y * chance A p H Y ^ m) := by
  rw [Vertex.mass,read_avg hd]
  refine Vertex.avg_congr (fun Y hy => ?_) _
  rw [←repeated hd hy p y H m,←Vertex.avg_scale]
  refine Vertex.avg_congr (fun D hs => ?_) _
  simp only [safe,gate,Erasure.mark,mem_filter,mem_powerset,on_book hy hs,true_and,
    read_page hd hy hs,okay]
  split_ifs <;> grind

end
end Flagship.Containers.Routing.Fibers
