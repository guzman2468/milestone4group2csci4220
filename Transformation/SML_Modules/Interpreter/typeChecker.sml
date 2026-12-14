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

  | typeOf _ = raise Fail("Error in TypeChecker.typeOf - this should never occur");

(* typeCheck: one equation for each grammar rule, following our Assignment 3 equations.
   The type checker only uses the environment (and the counter, so new locations are handed out the same
   way as in M). The store is never used. When a type error is found model_error is raised. *)

(* <program> ::= <statementList> *)
fun typeCheck(itree(inode("program", _), [statementList1]), m0) =
      typeCheck(statementList1, m0)

  (* <statementList> ::= <statement> <statementList> *)
  | typeCheck(itree(inode("statementList", _), [statement1, statementList1]), m0) =
      let
        val m1 = typeCheck(statement1, m0)
        val m2 = typeCheck(statementList1, m1)
      in
        m2
      end

  (* <statementList> ::= epsilon. In the TL parse tree the empty statement list is a statementList node
     whose only child is an empty "" leaf, so any statementList that is not the rule above is epsilon. *)
  | typeCheck(itree(inode("statementList", _), _), m0) =
      m0

  (* <declaration> ::= <type> id  with  <type> ::= "int" *)
  | typeCheck(itree(inode("declaration", _),
                    [itree(inode("type", _), [itree(inode("int", _), [])]),
                     id]), m0) =
      updateEnv(getLeaf(id), INT, new(m0), m0)

  (* <declaration> ::= <type> id  with  <type> ::= "bool" *)
  | typeCheck(itree(inode("declaration", _),
                    [itree(inode("type", _), [itree(inode("bool", _), [])]),
                     id]), m0) =
      updateEnv(getLeaf(id), BOOL, new(m0), m0)

  (* <assignment> ::= id ":=" <expr> *)
  | typeCheck(itree(inode("assignment", _),
                    [id, itree(inode(":=", _), []), expr1]), m0) =
      let
        val t1 = typeOf(expr1, m0)
        val t2 = getType(accessEnv(getLeaf(id), m0))
      in
        if t1 = t2 andalso t1 <> ERROR then
          m0
        else
          raise model_error
      end

  (* <incDec> ::= "++" id *)
  | typeCheck(itree(inode("incDec", _),
                    [itree(inode("++", _), []), id]), m0) =
      if getType(accessEnv(getLeaf(id), m0)) = INT then
        m0
      else
        raise model_error

  (* <incDec> ::= "--" id *)
  | typeCheck(itree(inode("incDec", _),
                    [itree(inode("--", _), []), id]), m0) =
      if getType(accessEnv(getLeaf(id), m0)) = INT then
        m0
      else
        raise model_error

  (* <incDec> ::= id "++" *)
  | typeCheck(itree(inode("incDec", _),
                    [id, itree(inode("++", _), [])]), m0) =
      if getType(accessEnv(getLeaf(id), m0)) = INT then
        m0
      else
        raise model_error

  (* <incDec> ::= id "--" *)
  | typeCheck(itree(inode("incDec", _),
                    [id, itree(inode("--", _), [])]), m0) =
      if getType(accessEnv(getLeaf(id), m0)) = INT then
        m0
      else
        raise model_error

  (* <printStatement> ::= "print" "(" <expr> ")" *)
  | typeCheck(itree(inode("printStatement", _),
                    [itree(inode("print", _), []),
                     itree(inode("(", _), []),
                     expr1,
                     itree(inode(")", _), [])]), m0) =
      let
        val t1 = typeOf(expr1, m0)
      in
        if t1 = INT orelse t1 = BOOL then
          m0
        else
          raise model_error
      end

  (* <ifStatement> ::= "if" "(" <expr> ")" <block> *)
  | typeCheck(itree(inode("ifStatement", _),
                    [itree(inode("if", _), []),
                     itree(inode("(", _), []),
                     expr1,
                     itree(inode(")", _), []),
                     block1]), m0) =
      if typeOf(expr1, m0) = BOOL then
        (typeCheck(block1, m0); m0)
      else
        raise model_error

  (* <ifStatement> ::= "if" "(" <expr> ")" <block> "else" <block> *)
  | typeCheck(itree(inode("ifStatement", _),
                    [itree(inode("if", _), []),
                     itree(inode("(", _), []),
                     expr1,
                     itree(inode(")", _), []),
                     block1,
                     itree(inode("else", _), []),
                     block2 as itree(inode("block", _), _)]), m0) =
      if typeOf(expr1, m0) = BOOL then
        (typeCheck(block1, m0);
         typeCheck(block2, m0);
         m0)
      else
        raise model_error

  (* <ifStatement> ::= "if" "(" <expr> ")" <block> "else" <ifStatement> *)
  | typeCheck(itree(inode("ifStatement", _),
                    [itree(inode("if", _), []),
                     itree(inode("(", _), []),
                     expr1,
                     itree(inode(")", _), []),
                     block1,
                     itree(inode("else", _), []),
                     ifStatement1 as itree(inode("ifStatement", _), _)]), m0) =
      if typeOf(expr1, m0) = BOOL then
        (typeCheck(block1, m0);
         typeCheck(ifStatement1, m0);
         m0)
      else
        raise model_error

  (* <whileStatement> ::= "while" "(" <expr> ")" <block> *)
  | typeCheck(itree(inode("whileStatement", _),
                    [itree(inode("while", _), []),
                     itree(inode("(", _), []),
                     expr1,
                     itree(inode(")", _), []),
                     block1]), m0) =
      if typeOf(expr1, m0) = BOOL then
        (typeCheck(block1, m0); m0)
      else
        raise model_error

  (* <forStatement> ::= "for" "(" <assignment> ";" <expr> ";" <forUpdate> ")" <block> *)
  | typeCheck(itree(inode("forStatement", _),
                    [itree(inode("for", _), []),
                     itree(inode("(", _), []),
                     assignment1,
                     itree(inode(";", _), []),
                     expr1,
                     itree(inode(";", _), []),
                     forUpdate1,
                     itree(inode(")", _), []),
                     block1]), m0) =
      let
        val m1 = typeCheck(assignment1, m0)
        val t1 = typeOf(expr1, m1)
      in
        if t1 = BOOL then
          (typeCheck(block1, m1);
           typeCheck(forUpdate1, m1);
           m1)
        else
          raise model_error
      end

  (* <forUpdate> ::= <assignment> *)
  | typeCheck(itree(inode("forUpdate", _), [assignment1 as itree(inode("assignment", _), _)]), m0) =
      typeCheck(assignment1, m0)

  (* <forUpdate> ::= <incDec> *)
  | typeCheck(itree(inode("forUpdate", _), [incDec1 as itree(inode("incDec", _), _)]), m0) =
      typeCheck(incDec1, m0)

  (* <block> ::= "{" <statementList> "}"
     declarations inside the block are not visible after it, so the model from before the block is returned *)
  | typeCheck(itree(inode("block", _),
                    [itree(inode("{", _), []),
                     statementList1,
                     itree(inode("}", _), [])]), m0) =
      (typeCheck(statementList1, m0); m0)

  (* <statement> ::= <declaration> ";" *)
  | typeCheck(itree(inode("statement", _),
                    [declaration1 as itree(inode("declaration", _), _), itree(inode(";", _), [])]), m0) =
      typeCheck(declaration1, m0)

  (* <statement> ::= <assignment> ";" *)
  | typeCheck(itree(inode("statement", _),
                    [assignment1 as itree(inode("assignment", _), _), itree(inode(";", _), [])]), m0) =
      typeCheck(assignment1, m0)

  (* <statement> ::= <incDec> ";" *)
  | typeCheck(itree(inode("statement", _),
                    [incDec1 as itree(inode("incDec", _), _), itree(inode(";", _), [])]), m0) =
      typeCheck(incDec1, m0)

  (* <statement> ::= <printStatement> ";" *)
  | typeCheck(itree(inode("statement", _),
                    [printStatement1 as itree(inode("printStatement", _), _), itree(inode(";", _), [])]), m0) =
      typeCheck(printStatement1, m0)

  (* <statement> ::= <ifStatement> *)
  | typeCheck(itree(inode("statement", _), [ifStatement1 as itree(inode("ifStatement", _), _)]), m0) =
      typeCheck(ifStatement1, m0)

  (* <statement> ::= <whileStatement> *)
  | typeCheck(itree(inode("statement", _), [whileStatement1 as itree(inode("whileStatement", _), _)]), m0) =
      typeCheck(whileStatement1, m0)

  (* <statement> ::= <forStatement> *)
  | typeCheck(itree(inode("statement", _), [forStatement1 as itree(inode("forStatement", _), _)]), m0) =
      typeCheck(forStatement1, m0)

  (* <statement> ::= <block> *)
  | typeCheck(itree(inode("statement", _), [block1 as itree(inode("block", _), _)]), m0) =
      typeCheck(block1, m0)

  | typeCheck(itree(inode(x_root, _), children), _) =
      raise General.Fail("\n\nIn typeCheck root = " ^ x_root ^ "\n\n")

  | typeCheck _ =
      raise Fail("Error in TypeChecker.typeCheck - this should never occur")

(* =========================================================================================================== *)  
end (* struct *)
(* =========================================================================================================== *)








