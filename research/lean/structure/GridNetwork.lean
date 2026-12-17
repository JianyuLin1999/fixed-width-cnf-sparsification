import GridConstruct

/-!
# A point lies in one row of each direction and distinct rows share at most one point
-/
namespace Flagship.Containers.Routing.Cross.Dense.Cells.Grid
open Finset Function Fragments Shadow
open scoped Classical
noncomputable section
variable {B I : Type} [Fintype B] [DecidableEq B] [Fintype I] [DecidableEq I]
variable {x y z : B} {i j : I}
variable {k m l r t n d : ℕ} {q p a b : ℝ}


theorem count (w : Words I B) :
    (univ.filter fun s : Id I B => w ∈ site (net s)).card = Fintype.card I := by
  have he : univ.filter (fun s : Id I B => w ∈ site (net s)) = univ.image (context w) := by
    ext s
    rw [mem_filter,row_iff,mem_image]
    constructor
    · exact fun h => ⟨s.1,mem_univ _,h.2⟩
    · rintro ⟨i,_,rfl⟩
      exact ⟨mem_univ _,rfl⟩
  have hi : Injective (context w) := fun _ _ h => congrArg Sigma.fst h
  rw [he,card_image_of_injective _ hi,card_univ]

theorem unique (s : Id I B) (v w : Words I B) (hv : v ∈ site (net s))
    (hw : w ∈ site (net s)) (hj : j ≠ s.1) : v j = w j := by
  have he := ((row_iff _ _).mp hv).trans ((row_iff _ _).mp hw).symm
  have hi : (fun l : {l : I // l ≠ s.1} => v l.1) = fun l => w l.1 := by
    simpa [context] using he
  exact congrFun hi ⟨j,hj⟩

theorem network (I B : Type) [Fintype B] [DecidableEq B] [Fintype I] [DecidableEq I] :
    Network (net (B:=B) (I:=I)) (Fintype.card I) := by
  refine ⟨blocks,?_,count⟩
  intro s t hn
  apply card_le_one.mpr
  intro v hv w hw
  obtain ⟨hv,hv'⟩ := mem_inter.mp hv
  obtain ⟨hw,hw'⟩ := mem_inter.mp hw
  have h : s.1 ≠ t.1 := fun he => hn (((row_iff _ _).mp hv).symm.trans
    (by rw [he]; exact (row_iff _ _).mp hv'))
  funext i
  by_cases hi : i = s.1
  · exact unique t v w hv' hw' (hi ▸ h)
  · exact unique s v w hv hw hi

end
end Flagship.Containers.Routing.Cross.Dense.Cells.Grid
