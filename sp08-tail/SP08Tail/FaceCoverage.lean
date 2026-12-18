import SP08Tail.Coverage

/-!
The split-cone check, which states a face obligation as data.
-/

-- module SplitConeChecks
section
namespace IntervalSpread.Certificate
namespace CoverTree

def isFork : CoverTree → Bool
  | .leaf .. => false
  | .fork .. => true

def branch (side : Bool) : CoverTree → CoverTree
  | .fork _ a b => if side then b else a
  | .leaf i n w => .leaf i n w

def branchContext (hs : List Form) (side : Bool) : CoverTree → List Form
  | .fork h _ _ => (if side then h.smul (-1) else h)::hs
  | .leaf .. => hs

theorem splitCheck {charts : Array (MassData ChartRow)} {target : MassData Form}
    {hs : List Form} {t : CoverTree} (fork : t.isFork=true)
    (positive : (branch false t).check charts target (branchContext hs false t)=true)
    (negative : (branch true t).check charts target (branchContext hs true t)=true) :
    t.check charts target hs=true := by
  cases t with
  | leaf => exact nomatch fork
  | fork h a b => exact Bool.and_eq_true_iff.mpr ⟨positive,negative⟩

end CoverTree
end IntervalSpread.Certificate

namespace IntervalSpread.Certificate

structure CoverCheckTask where
  tree : CoverTree
  hs : List Form

def CoverCheckTask.child (u : CoverCheckTask) (side : Bool) : CoverCheckTask :=
  ⟨u.tree.branch side,u.tree.branchContext u.hs side⟩

def CoverCheckTask.passes (u : CoverCheckTask) (rows : Array (MassData ChartRow)) (target : MassData Form) :=
  u.tree.check rows target u.hs

theorem CoverCheckTask.join {u : CoverCheckTask} {rows : Array (MassData ChartRow)} {target : MassData Form}
    (h : u.tree.isFork=true) (a : (u.child false).passes rows target=true) (b : (u.child true).passes rows target=true) :
    u.passes rows target=true := CoverTree.splitCheck h a b

end IntervalSpread.Certificate
end
