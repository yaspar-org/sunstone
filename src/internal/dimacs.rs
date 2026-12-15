// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! DIMACS CNF parsing

use std::fmt;

/// Why a DIMACS input was rejected.
#[derive(Debug, PartialEq, Eq)]
pub enum DimacsError {
    MissingHeader,
    MalformedHeader(String),
    DuplicateHeader,
    VariableOutOfRange { var: u32, max: u32 },
    BadLiteral(String),
    UnterminatedClause,
    ClauseCountMismatch { declared: usize, found: usize },
}

impl fmt::Display for DimacsError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            DimacsError::MissingHeader => write!(f, "missing `p cnf` header"),
            DimacsError::MalformedHeader(l) => write!(f, "malformed header: {l:?}"),
            DimacsError::DuplicateHeader => write!(f, "more than one `p cnf` header"),
            DimacsError::VariableOutOfRange { var, max } => {
                write!(f, "variable {var} exceeds declared maximum {max}")
            }
            DimacsError::BadLiteral(t) => write!(f, "invalid literal token: {t:?}"),
            DimacsError::UnterminatedClause => write!(f, "last clause is not terminated by 0"),
            DimacsError::ClauseCountMismatch { declared, found } => {
                write!(f, "declared {declared} clauses but found {found}")
            }
        }
    }
}

impl std::error::Error for DimacsError {}

/// Parse DIMACS CNF into clauses
pub fn parse_dimacs(input: &str) -> Result<Vec<Vec<i32>>, DimacsError> {
    let mut clauses: Vec<Vec<i32>> = Vec::new();
    let mut cur: Vec<i32> = Vec::new();
    let mut header: Option<(u32, usize)> = None;

    for line in input.lines() {
        let line = line.trim();
        if line.is_empty() || line.starts_with('c') {
            continue;
        }
        if line.starts_with('p') {
            if header.is_some() {
                return Err(DimacsError::DuplicateHeader);
            }
            let parts: Vec<&str> = line.split_whitespace().collect();
            match parts.as_slice() {
                ["p", "cnf", v, c] => {
                    let vars = v
                        .parse::<u32>()
                        .map_err(|_| DimacsError::MalformedHeader(line.to_string()))?;
                    let count = c
                        .parse::<usize>()
                        .map_err(|_| DimacsError::MalformedHeader(line.to_string()))?;
                    header = Some((vars, count));
                }
                _ => return Err(DimacsError::MalformedHeader(line.to_string())),
            }
            continue;
        }

        let (max_var, _) = header.ok_or(DimacsError::MissingHeader)?;
        for tok in line.split_whitespace() {
            let lit = tok
                .parse::<i32>()
                .map_err(|_| DimacsError::BadLiteral(tok.to_string()))?;
            if lit == 0 {
                clauses.push(std::mem::take(&mut cur));
            } else if lit == i32::MIN {
                return Err(DimacsError::BadLiteral(tok.to_string()));
            } else {
                let var = lit.unsigned_abs();
                if var > max_var {
                    return Err(DimacsError::VariableOutOfRange { var, max: max_var });
                }
                cur.push(lit);
            }
        }
    }

    let (_, declared) = header.ok_or(DimacsError::MissingHeader)?;
    if !cur.is_empty() {
        return Err(DimacsError::UnterminatedClause);
    }
    if clauses.len() != declared {
        return Err(DimacsError::ClauseCountMismatch {
            declared,
            found: clauses.len(),
        });
    }
    Ok(clauses)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rejects_second_header() {
        let r = parse_dimacs("p cnf 2 1\n1 0\np cnf 3 2\n3 0\n");
        assert_eq!(r, Err(DimacsError::DuplicateHeader));
    }

    #[test]
    fn rejects_header_without_space() {
        assert_eq!(
            parse_dimacs("pcnf 2 1\n1 2 0\n"),
            Err(DimacsError::MalformedHeader("pcnf 2 1".to_string()))
        );
        assert_eq!(parse_dimacs("p  cnf\t2 1\n1 2 0\n"), Ok(vec![vec![1, 2]]));
    }

    #[test]
    fn rejects_unterminated_clause() {
        assert_eq!(
            parse_dimacs("p cnf 2 2\n1 0\n-1 2"),
            Err(DimacsError::UnterminatedClause)
        );
    }
}
