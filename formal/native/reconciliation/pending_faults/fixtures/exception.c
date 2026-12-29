enum kind_zexception { Kind_zError_ConstrainedUnpredictable };
struct zexception {
  enum kind_zexception kind;
};
struct zexception *current_exception = NULL;
