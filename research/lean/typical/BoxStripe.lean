import BoxSpares

/-!
# Covering the remaining red cells along a single coordinate
-/
namespace Typical.Boxes
open Finset Filter Function
open scoped Classical Topology
noncomputable section
variable {I J K U V W X Y Z A B C D : Type} {k n s m b r u v d h l : ℕ}
variable {p q a c x y z t L M N H R δ ε η γ β θ : ℝ}
open Real Color
variable [Fintype J] [DecidableEq J] [Fintype U] [Fintype V]
variable [DecidableEq U] [DecidableEq V] [Fintype X] [Fintype Y]


def point (v : Grid J U) : Rect J U := fun j => {v j}

def stripe (i : J) (v : Grid J U) (S : Finset U) : Rect J U :=
  update (point v) i S

omit [Fintype U] [DecidableEq U] in
theorem point_mem (v w : Grid J U) : w ∈ cells (point v) ↔ w = v := by
  simp [point,funext_iff]

omit [Fintype U] [DecidableEq U] in
theorem stripe_mem (i : J) (v w : Grid J U) (S : Finset U) :
    w ∈ cells (stripe i v S) ↔ ∃ u ∈ S, update v i u = w := by
  rw [mem_cells]
  constructor
  · intro h
    refine ⟨w i,by simpa [stripe] using h i,?_⟩
    ext j
    by_cases he : j = i
    · simp [he]
    symm
    simpa [stripe,point,he] using (show w j ∈ stripe i v S j from h j)
  rintro ⟨u,hu,rfl⟩ j
  by_cases he : j = i <;> simp [stripe,point,he,hu]

def atomBook (U : Type) [Fintype U] [DecidableEq U] (q : ℝ) : Book U :=
  spares U q ∪ univ.image (fun u => {u})

def touch (x : Picture J U) (q : ℝ) (i : J) (v : Grid J U) : Pack J U :=
  if line x i v ∈ spares U q then {stripe i v (line x i v)}
  else (line x i v).image (fun u => point (update v i u))

theorem touch_spec (x : Picture J U) (q : ℝ) (i : J) (v w : Grid J U) :
    w ∈ paint (touch x q i v) ↔ ∃ u ∈ line x i v, update v i u = w := by
  unfold touch paint
  split
  · simp [-mem_cells,stripe_mem]
  simp [-mem_cells,point_mem,eq_comm]

theorem touch_fits (x : Picture J U) (q : ℝ) (i : J) (v : Grid J U) :
    Fits (touch x q i v) (atomBook U q) := by
  intro A ha j
  have hpt : ∀ v : Grid J U, point v j ∈ atomBook U q := fun v =>
    mem_union_right _ (mem_image_of_mem _ (mem_univ (v j)))
  unfold touch at ha
  split at ha
  · rename_i he
    obtain rfl := mem_singleton.mp ha
    by_cases hh : j = i
    · simp only [stripe,hh,update_self]
      exact mem_union_left _ he
    simpa [stripe,hh] using hpt v
  obtain ⟨u,_,rfl⟩ := mem_image.mp ha
  exact hpt _

def sweep (i : J) (q : ℝ) [Nonempty U] : Stage J U U where
  book := atomBook U q
  law := Law.flat _
  play x a := (univ.filter (fun v => v i = a)).biUnion (touch x q i)
  has x a A ha j := by
    obtain ⟨v,_,hv⟩ := mem_biUnion.mp ha
    exact touch_fits x q i v A hv j
  valid x a w h := by
    obtain ⟨A,hA,hw⟩ := mem_biUnion.mp h
    obtain ⟨v,_,hv⟩ := mem_biUnion.mp hA
    have he := (touch_spec x q i v w).mp (mem_biUnion.mpr ⟨A,hv,hw⟩)
    obtain ⟨u,hu,rfl⟩ := he
    simp [(mem_filter.mp hu).2]

def Stage.Finishes (M : Stage J U X) :=
  ∀ x w v, x v = red → v ∈ paint (M.play x w)

theorem swept (i : J) (q : ℝ) [Nonempty U] : (sweep (U:=U) i q).Finishes := by
  intro x a w hw
  let v := update w i a
  have h : w ∈ paint (touch x q i v) := by
    apply (touch_spec ..).mpr
    refine ⟨w i,?_,?_⟩ <;> simp [line,v,hw]
  obtain ⟨A,hA,he⟩ := mem_biUnion.mp h
  exact mem_biUnion.mpr ⟨A,mem_biUnion.mpr ⟨v,by simp [v],hA⟩,he⟩

theorem Stage.finished (M : Stage J U X) (N : Stage J V Y) (h : N.Finishes) :
    (M.chain N).Finishes := by
  intro x w v hv
  simp only [chain,both,paint_union,paint_rows,paint_cols]
  apply or_iff_not_imp_left.mpr
  intro hn
  apply h
  simp [col,out,revise,hn,byRows,grid_eta,hv]

end
end Typical.Boxes
