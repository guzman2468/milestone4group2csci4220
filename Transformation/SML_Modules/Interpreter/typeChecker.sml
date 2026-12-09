(* =========================================================================================================== *)
structure TypeChecker =
struct

open Model;
open CONCRETE_REPRESENTATION;

(* =========================================================================================================== *)
(*
    Here is where your typeCheck and typeOf definitions go. The primary challenge here is to translate the parse 
    expression notation we used in M2 to the actual SML tree patterns used in the TL System. See the comments in
    the semantics.sml file for a more detailed discussion on this topic. 
*)

(* can comment out type check and do semantics first, or vice versa*)

 fun typeCheck( itree(inode("program",_), [ stmt_list ] ), m) = m
  | typeCheck( itree(inode(x_root,_), children),_) = raise General.Fail("\n\nIn typeCheck root = " ^ x_root ^ "\n\n")
  | typeCheck _ = raise Fail("Error in Model.typeCheck - this should never occur")


(* For <expr> and its 2 rules *)

fun typeOf (itree(inode("expr", _),
                 [expr1, itree(inode("or", _), []), andExpr1]), m0) =
    let
        val t1 = typeOf(expr1, m0)
        val t2 = typeOf(andExpr1, m0)
    in
        if t1 = BOOL andalso t2 = BOOL then BOOL
        else ERROR
    end

  | typeOf (itree(inode("expr", _), [andExpr1]), m0) = typeOf(andExpr1, m0)
  
(* For <andExpr> and its 2 rules *)

  | typeOf (itree(inode("andExpr", _),
                 [andExpr1, itree(inode("and", _), []), eqExpr1]), m0) =
    let
        val t1 = typeOf(andExpr1, m0)
        val t2 = typeOf(eqExpr1, m0)
    in
        if t1 = BOOL andalso t2 = BOOL then BOOL
        else ERROR
    end

  | typeOf (itree(inode("andExpr", _), [eqExpr1]), m0) = typeOf(eqExpr1, m0)
  
  (* For <eqExpr> and its 3 rules *)

  | typeOf (itree(inode("eqExpr", _),
                 [eqExpr1, itree(inode("=", _), []), relExpr1]), m0) =
    let
        val t1 = typeOf(eqExpr1, m0)
        val t2 = typeOf(relExpr1, m0)
    in
        if t1 = t2 andalso t1 <> ERROR then BOOL
        else ERROR
    end

  | typeOf (itree(inode("eqExpr", _),
                 [eqExpr1, itree(inode("!=", _), []), relExpr1]), m0) =
    let
        val t1 = typeOf(eqExpr1, m0)
        val t2 = typeOf(relExpr1, m0)
    in
        if t1 = t2 andalso t1 <> ERROR then BOOL
        else ERROR
    end

  | typeOf (itree(inode("eqExpr", _), [relExpr1]), m0) = typeOf(relExpr1, m0)
  
  (* For <relExpr> and its 3 rules *)

  | typeOf (itree(inode("relExpr", _),
                 [addExpr1, itree(inode("<", _), []), addExpr2]), m0) =
    let
        val t1 = typeOf(addExpr1, m0)
        val t2 = typeOf(addExpr2, m0)
    in
        if t1 = INT andalso t2 = INT then BOOL
        else ERROR
    end

  | typeOf (itree(inode("relExpr", _),
                 [addExpr1, itree(inode(">", _), []), addExpr2]), m0) =
    let
        val t1 = typeOf(addExpr1, m0)
        val t2 = typeOf(addExpr2, m0)
    in
        if t1 = INT andalso t2 = INT then BOOL
        else ERROR
    end

  | typeOf (itree(inode("relExpr", _), [addExpr1]), m0) = typeOf(addExpr1, m0)
  
  (* For <addExpr> and its 3 rules *)

  | typeOf (itree(inode("addExpr", _),
                 [addExpr1, itree(inode("+", _), []), mulExpr1]), m0) =
    let
        val t1 = typeOf(addExpr1, m0)
        val t2 = typeOf(mulExpr1, m0)
    in
        if t1 = INT andalso t2 = INT then INT
        else ERROR
    end

  | typeOf (itree(inode("addExpr", _),
                 [addExpr1, itree(inode("-", _), []), mulExpr1]), m0) =
    let
        val t1 = typeOf(addExpr1, m0)
        val t2 = typeOf(mulExpr1, m0)
    in
        if t1 = INT andalso t2 = INT then INT
        else ERROR
    end

  | typeOf (itree(inode("addExpr", _), [mulExpr1]), m0) = typeOf(mulExpr1, m0)
  
  (* For <mulExpr> and its 4 rules *)

  | typeOf (itree(inode("mulExpr", _),
                 [mulExpr1, itree(inode("*", _), []), unaryExpr1]), m0) =
    let
        val t1 = typeOf(mulExpr1, m0)
        val t2 = typeOf(unaryExpr1, m0)
    in
        if t1 = INT andalso t2 = INT then INT
        else ERROR
    end

  | typeOf (itree(inode("mulExpr", _),
                 [mulExpr1, itree(inode("div", _), []), unaryExpr1]), m0) =
    let
        val t1 = typeOf(mulExpr1, m0)
        val t2 = typeOf(unaryExpr1, m0)
    in
        if t1 = INT andalso t2 = INT then INT
        else ERROR
    end

  | typeOf (itree(inode("mulExpr", _),
                 [mulExpr1, itree(inode("mod", _), []), unaryExpr1]), m0) =
    let
        val t1 = typeOf(mulExpr1, m0)
        val t2 = typeOf(unaryExpr1, m0)
    in
        if t1 = INT andalso t2 = INT then INT
        else ERROR
    end

  | typeOf (itree(inode("mulExpr", _), [unaryExpr1]), m0) = typeOf(unaryExpr1, m0)
  
  (* For <unaryExpr> and its 3 rules *)

  | typeOf (itree(inode("unaryExpr", _),
                 [itree(inode("-", _), []), unaryExpr1]), m0) =
    let
        val t1 = typeOf(unaryExpr1, m0)
    in
        if t1 = INT then INT
        else ERROR
    end

  | typeOf (itree(inode("unaryExpr", _),
                 [itree(inode("not", _), []), unaryExpr1]), m0) =
    let
        val t1 = typeOf(unaryExpr1, m0)
    in
        if t1 = BOOL then BOOL
        else ERROR
    end

  | typeOf (itree(inode("unaryExpr", _), [powExpr1]), m0) = typeOf(powExpr1, m0)
  
  (* For <powExpr> and its 2 rules *)

  | typeOf (itree(inode("powExpr", _),
                 [primary1, itree(inode("^", _), []), powExpr1]), m0) =
    let
        val t1 = typeOf(primary1, m0)
        val t2 = typeOf(powExpr1, m0)
    in
        if t1 = INT andalso t2 = INT then INT
        else ERROR
    end

  | typeOf (itree(inode("powExpr", _), [primary1]), m0) = typeOf(primary1, m0)
  
  (* For <primary> and its 10 rules *)

  | typeOf (itree(inode("primary", _),
                 [itree(inode("integer", _), _)]), m0) = INT

  | typeOf (itree(inode("primary", _),
                 [itree(inode("true", _), [])]), m0) = BOOL

  | typeOf (itree(inode("primary", _),
                 [itree(inode("false", _), [])]), m0) = BOOL

  | typeOf (itree(inode("primary", _),
                 [id as itree(inode("id", _), _)]), m0) = getType(accessEnv(getLeaf(id), m0))

  | typeOf (itree(inode("primary", _),
                 [id, itree(inode("++", _), [])]), m0) =
    let
        val t1 = getType(accessEnv(getLeaf(id), m0))
    in
        if t1 = INT then INT
        else ERROR
    end

  | typeOf (itree(inode("primary", _),
                 [id, itree(inode("--", _), [])]), m0) =
    let
        val t1 = getType(accessEnv(getLeaf(id), m0))
    in
        if t1 = INT then INT
        else ERROR
    end

  | typeOf (itree(inode("primary", _),
                 [itree(inode("++", _), []), id]), m0) =
    let
        val t1 = getType(accessEnv(getLeaf(id), m0))
    in
        if t1 = INT then INT
        else ERROR
    end

  | typeOf (itree(inode("primary", _),
                 [itree(inode("--", _), []), id]), m0) =
    let
        val t1 = getType(accessEnv(getLeaf(id), m0))
    in
        if t1 = INT then INT
        else ERROR
    end

  | typeOf (itree(inode("primary", _),
                 [itree(inode("(", _), []),
                  expr1,
                  itree(inode(")", _), [])]), m0) = typeOf(expr1, m0)

  | typeOf (itree(inode("primary", _),
                 [itree(inode("|", _), []),
                  expr1,
                  itree(inode("|", _), [])]), m0) =
    let
        val t1 = typeOf(expr1, m0)
    in
        if t1 = INT then INT
        else ERROR
    end
    
  | typeOf( itree(inode(x_root,_), children),_) = raise General.Fail("\n\nIn typeOf root = " ^ x_root ^ "\n\n")

  | typeOf _ = raise Fail("Error in Model.typeOf - this should never occur");

(* WIP TypeChecker implementation*)
fun typeCheck(itree(inode("program", _), [stmt_list]), m) =
      typeCheck(stmt_list, m)

  | typeCheck(itree(inode("stmt_list", _), [statement, stmt_list]), m) =
      let
        val m1 = typeCheck(statement, m)
        val m2 = typeCheck(stmt_list, m1)
      in
        m2
      end

  | typeCheck(itree(inode("stmt_list", _), [statement]), m) =
      typeCheck(statement, m)

  | typeCheck(itree(inode("declaration", _),
                    [itree(inode("type", _), [itree(inode("int", _), [])]),
                     id]), m) =
      updateEnv(getLeaf(id), INT, new(), m)

  | typeCheck(itree(inode("declaration", _),
                    [itree(inode("type", _), [itree(inode("bool", _), [])]),
                     id]), m) =
      updateEnv(getLeaf(id), BOOL, new(), m)

  | typeCheck(itree(inode("assignment", _),
                    [id, itree(inode(":=", _), []), expr]), m) =
      let
        val t1 = typeOf(expr, m)
        val t2 = getType(accessEnv(getLeaf(id), m))
      in
        if t1 = t2 andalso t1 <> ERROR then
          m
        else
          raise model_error
      end

  | typeCheck(itree(inode("incDec", _),
                    [itree(inode("++", _), []), id]), m) =
      if getType(accessEnv(getLeaf(id), m)) = INT then
        m
      else
        raise model_error

  | typeCheck(itree(inode("incDec", _),
                    [itree(inode("--", _), []), id]), m) =
      if getType(accessEnv(getLeaf(id), m)) = INT then
        m
      else
        raise model_error

  | typeCheck(itree(inode("incDec", _),
                    [id, itree(inode("++", _), [])]), m) =
      if getType(accessEnv(getLeaf(id), m)) = INT then
        m
      else
        raise model_error

  | typeCheck(itree(inode("incDec", _),
                    [id, itree(inode("--", _), [])]), m) =
      if getType(accessEnv(getLeaf(id), m)) = INT then
        m
      else
        raise model_error

  | typeCheck(itree(inode("print", _),
                    [itree(inode("print", _), []),
                     itree(inode("(", _), []),
                     expr,
                     itree(inode(")", _), [])]), m) =
      let
        val t1 = typeOf(expr, m)
      in
        if t1 = INT orelse t1 = BOOL then
          m
        else
          raise model_error
      end

  | typeCheck(itree(inode("ifStatement", _),
                    [itree(inode("if", _), []),
                     itree(inode("(", _), []),
                     expr,
                     itree(inode(")", _), []),
                     block]), m) =
      if typeOf(expr, m) = BOOL then
        (typeCheck(block, m); m)
      else
        raise model_error

  | typeCheck(itree(inode("ifStatement", _),
                    [itree(inode("if", _), []),
                     itree(inode("(", _), []),
                     expr,
                     itree(inode(")", _), []),
                     block1,
                     itree(inode("else", _), []),
                     block2]), m) =
      if typeOf(expr, m) = BOOL then
        (typeCheck(block1, m);
         typeCheck(block2, m);
         m)
      else
        raise model_error

  | typeCheck(itree(inode("ifStatement", _),
                    [itree(inode("if", _), []),
                     itree(inode("(", _), []),
                     expr,
                     itree(inode(")", _), []),
                     block,
                     itree(inode("else", _), []),
                     ifStatement]), m) =
      if typeOf(expr, m) = BOOL then
        (typeCheck(block, m);
         typeCheck(ifStatement, m);
         m)
      else
        raise model_error

  | typeCheck(itree(inode("whileStatement", _),
                    [itree(inode("while", _), []),
                     itree(inode("(", _), []),
                     expr,
                     itree(inode(")", _), []),
                     block]), m) =
      if typeOf(expr, m) = BOOL then
        (typeCheck(block, m); m)
      else
        raise model_error

  | typeCheck(itree(inode("forStatement", _),
                    [itree(inode("for", _), []),
                     itree(inode("(", _), []),
                     assignment,
                     itree(inode(";", _), []),
                     expr,
                     itree(inode(";", _), []),
                     forUpdate,
                     itree(inode(")", _), []),
                     block]), m) =
      let
        val m1 = typeCheck(assignment, m)
        val t1 = typeOf(expr, m1)
      in
        if t1 = BOOL then
          (typeCheck(block, m1);
           typeCheck(forUpdate, m1);
           m1)
        else
          raise model_error
      end

  | typeCheck(itree(inode("forUpdate", _), [assignment]), m) =
      typeCheck(assignment, m)

  | typeCheck(itree(inode("forUpdate", _), [incDec]), m) =
      typeCheck(incDec, m)

  | typeCheck(itree(inode("block", _),
                    [itree(inode("{", _), []),
                     stmt_list,
                     itree(inode("}", _), [])]), m) =
      (typeCheck(stmt_list, m); m)

  | typeCheck(itree(inode("block", _),
                    [itree(inode("{", _), []),
                     itree(inode("}", _), [])]), m) =
      m

  | typeCheck(itree(inode("statement", _), [declaration,
                    itree(inode(";", _), [])]), m) =
      typeCheck(declaration, m)

  | typeCheck(itree(inode("statement", _), [assignment,
                    itree(inode(";", _), [])]), m) =
      typeCheck(assignment, m)

  | typeCheck(itree(inode("statement", _), [incDec,
                    itree(inode(";", _), [])]), m) =
      typeCheck(incDec, m)

  | typeCheck(itree(inode("statement", _), [printStatement,
                    itree(inode(";", _), [])]), m) =
      typeCheck(printStatement, m)

  | typeCheck(itree(inode("statement", _), [ifStatement]), m) =
      typeCheck(ifStatement, m)

  | typeCheck(itree(inode("statement", _), [whileStatement]), m) =
      typeCheck(whileStatement, m)

  | typeCheck(itree(inode("statement", _), [forStatement]), m) =
      typeCheck(forStatement, m)

  | typeCheck(itree(inode("statement", _), [block]), m) =
      typeCheck(block, m)

  | typeCheck(itree(inode(x_root, _), children), _) =
      raise General.Fail("\n\nIn typeCheck root = " ^ x_root ^ "\n\n")

  | typeCheck _ =
      raise Fail("Error in Model.typeCheck - this should never occur")
(* =========================================================================================================== *)  
end (* struct *)
(* =========================================================================================================== *)








