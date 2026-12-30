unit z__TopLevel(unit zgsz3226336)
{
  __label__ try_146572, try_146573, try_146574, post_exception_handlers_146571, end_function_146575, end_block_exception_146579;

  unit zcbz314445;
  enum zBranchType zBranchTaken;
  zBranchTaken = zundefined_BranchType(UNIT);
  bool zinterrupt_taken;
  zinterrupt_taken = false;
  {
    bool zgaz3311498;
    zgaz3311498 = zHalted(UNIT);
    unit zgsz3226337;
    if (zgaz3311498) {
      __label__ cleanup_146576, end_cleanup_146577;

      zcbz314445 = UNIT;
      goto cleanup_146576;
      /* unreachable after return */
      goto end_cleanup_146577;
    cleanup_146576: ;
      goto end_function_146575;
    end_cleanup_146577: ;
    } else {  zgsz3226337 = UNIT;  }
  }
  struct zInterruptReq zghz3253948;
  {
    zghz3253948.ziesb_req = false;
    zghz3253948.ztake_FIQ = false;
    zghz3253948.ztake_IRQ = false;
    zghz3253948.ztake_SE = false;
    zghz3253948.ztake_vFIQ = false;
    zghz3253948.ztake_vIRQ = false;
    zghz3253948.ztake_vSE = false;
  }
  {
    zghz3253948.ztake_SE = true;
    unit zgsz3226344;
    zgsz3226344 = UNIT;
  }
  {
    zghz3253948.ztake_vSE = true;
    unit zgsz3226343;
    zgsz3226343 = UNIT;
  }
  {
    zghz3253948.ztake_IRQ = true;
    unit zgsz3226342;
    zgsz3226342 = UNIT;
  }
  {
    zghz3253948.ztake_vIRQ = true;
    unit zgsz3226341;
    zgsz3226341 = UNIT;
  }
  {
    zghz3253948.ztake_FIQ = true;
    unit zgsz3226340;
    zgsz3226340 = UNIT;
  }
  {
    zghz3253948.ztake_vFIQ = true;
    unit zgsz3226339;
    zgsz3226339 = UNIT;
  }
  unit zgsz3226348;
  { /* try */
    __label__ end_block_exception_146578;

    bool zinterrupt_takenshadowz35341;
    {
      zinterrupt_takenshadowz35341 = zTakePendingInterrupts(zghz3253948);
      if (have_exception) {

        goto end_block_exception_146578;
      }
    }
    {
      bool zgaz3311499;
      zgaz3311499 = not(zinterrupt_takenshadowz35341);
      unit zgsz3226345;
      if (zgaz3311499) {
        {
          bool zgaz3311500;
          zgaz3311500 = eq_zBranchType(zBranchtypetaken, zBranchType_RESET);
          unit zgsz3226346;
          if (zgaz3311500) {
            {
              unit zgsz3226347;
              {
                zgsz3226347 = zCheckResetCatch(UNIT);
                if (have_exception) {






                  goto end_block_exception_146578;
                }
              }
            }
            zBranchtypetaken = zBranchType_UNKNOWN;
            zgsz3226346 = UNIT;
          } else {  zgsz3226346 = UNIT;  }
        }
        {
          zgsz3226345 = z__InstructionExecute(UNIT);
          if (have_exception) {



            goto end_block_exception_146578;
          }
        }
      } else {  zgsz3226345 = UNIT;  }
    }
    zgsz3226348 = UNIT;
  end_block_exception_146578: ;
  }
  if (!(have_exception)) goto post_exception_handlers_146571;
  have_exception = false;
  {
    if ((*current_exception).kind != Kind_zError_SError) goto try_146572;
    bool ziesb_req;
    ziesb_req = (*current_exception).zError_SError;
    bool zgaz3311501;
    zgaz3311501 = zUsingAArch32(UNIT);
    if (zgaz3311501) {
      {
        zgsz3226348 = zAArch32_TakePhysicalSErrorException(ziesb_req);
        if (have_exception) {





          goto end_block_exception_146579;
        }
      }
    } else {
      {
        zgsz3226348 = zAArch64_TakePhysicalSErrorException(ziesb_req);
        if (have_exception) {





          goto end_block_exception_146579;
        }
      }
    }
    goto post_exception_handlers_146571;
  }
try_146572: ;
  {
    if ((*current_exception).kind != Kind_zError_ExceptionTaken) goto try_146573;
    zgsz3226348 = UNIT;
    goto post_exception_handlers_146571;
  }
try_146573: ;
  {
    have_exception = true;
    COPY(sail_string)(throw_location, "src/fetch.sail:377.13-377.21");
    goto end_block_exception_146579;
    /* unreachable after throw */
    goto post_exception_handlers_146571;
  }
try_146574: ;
  have_exception = true;
post_exception_handlers_146571: ;
  zcbz314445 = zgsz3226348;


end_function_146575: ;
  return zcbz314445;
end_block_exception_146579: ;

  return UNIT;
}
